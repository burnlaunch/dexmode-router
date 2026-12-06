// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import { PoolKey, SwapParams, IPoolManager } from "./DexmodeRouter.sol";
interface IERC20 { function transfer(address to, uint256 amount) external returns (bool); function transferFrom(address from, address to, uint256 amount) external returns (bool); }
interface IWETH { function deposit() external payable; function withdraw(uint256) external; function transfer(address, uint256) external returns (bool); }

/// @title dexmode router v2 (multi-hop)
/// @notice Exact-input swaps over 1 to 3 Uniswap V4 pools on Elysium's two pool managers, for the caller only,
///         e.g. HYPE -> KNTQ -> coin in one transaction. Can wrap HYPE into WHYPE before the first pool and unwrap after the last.
///         A fixed 0.2% fee is taken ONCE per trade, only in the pair coin (HYPE, WHYPE or KNTQ): from the input when the trade
///         starts with a pair coin, otherwise from the output, which must then be a pair coin. The fee goes straight to the fee wallet.
/// @dev    No owner, no admin, no upgrade, no pause. Fee and fee wallet can never change. Coins between hops pass through this
///         contract inside the same transaction only (every hop spends the whole output of the one before); nothing stays here.
contract DexmodeRouterV2 {
    struct Hop { address pm; PoolKey key; bool zeroForOne; }

    uint256 public constant FEE_BPS = 20;   // 0.2%
    address public constant WHYPE = 0xbA876237B0F021A6c6D852d6c26E107997cC5E81;
    address public constant KNTQ = 0xe45a355d9e9cAd2aD85F2d03E3eE3102A036acF0;
    address public constant PM_MAIN = 0xE2e105d3F7209A9DA11f83cCf3E7398a753823F1;    // Montra, Uniswap, Ascend and others
    address public constant PM_ELEOS = 0x5c54A7293D96B11a29A0256eE8dfdBC3059637Da;   // Eleos
    uint256 public constant MAX_HOPS = 3;
    address public immutable feeWallet;

    address private active;   // pool manager of the hop in progress; also the reentrancy lock
    bool private busy;

    error BadPoolManager(); error BadPath(); error NoPairCoin(); error BadValue(); error Expired(); error Busy();
    error NotPoolManager(); error Unexpected(); error TooLittle(uint256 got, uint256 minOut); error PayFailed();

    event Trade(address indexed trader, address indexed tokenIn, address indexed tokenOut, uint256 amountIn, uint256 amountOut, uint256 fee, address feeCoin, uint256 hops);

    constructor(address feeWallet_) { if (feeWallet_ == address(0)) revert Unexpected(); feeWallet = feeWallet_; }

    function isPairCoin(address c) public pure returns (bool) { return c == address(0) || c == WHYPE || c == KNTQ; }
    function _in(Hop calldata h) private pure returns (address) { return h.zeroForOne ? h.key.currency0 : h.key.currency1; }
    function _out(Hop calldata h) private pure returns (address) { return h.zeroForOne ? h.key.currency1 : h.key.currency0; }

    /// @param path       1 to 3 hops; each hop's input coin is the previous hop's output coin
    /// @param amountIn   everything the trader pays, fee included (HYPE: send exactly this as value)
    /// @param minOut     the least the trader accepts, after the fee
    /// @param wrapIn     pay HYPE (value) while the first pool takes WHYPE
    /// @param unwrapOut  receive HYPE while the last pool pays WHYPE
    function swap(Hop[] calldata path, uint256 amountIn, uint256 minOut, uint256 deadline, bool wrapIn, bool unwrapOut)
        external payable returns (uint256 out)
    {
        if (busy) revert Busy(); busy = true;
        if (block.timestamp > deadline) revert Expired();
        uint256 n = path.length; if (n == 0 || n > MAX_HOPS || amountIn == 0 || amountIn > type(uint128).max) revert BadPath();
        for (uint256 i; i < n; i++) {
            if (path[i].pm != PM_MAIN && path[i].pm != PM_ELEOS) revert BadPoolManager();
            if (i > 0 && _in(path[i]) != _out(path[i - 1])) revert BadPath();
        }
        address tin = _in(path[0]); address tout = _out(path[n - 1]);
        if (wrapIn && tin != WHYPE) revert BadPath(); if (unwrapOut && tout != WHYPE) revert BadPath();
        bool payNative = tin == address(0) || wrapIn;
        if (msg.value != (payNative ? amountIn : 0)) revert BadValue();
        address userOut = unwrapOut ? address(0) : tout;
        bool feeFromIn = isPairCoin(tin); if (!feeFromIn && !isPairCoin(tout)) revert NoPairCoin();

        uint256 fee; uint256 amt = amountIn;
        if (feeFromIn) {
            fee = amountIn * FEE_BPS / 10_000; amt = amountIn - fee;
            if (fee > 0) { if (payNative) _sendHype(feeWallet, fee); else if (!IERC20(tin).transferFrom(msg.sender, feeWallet, fee)) revert PayFailed(); }
        }
        if (wrapIn) IWETH(WHYPE).deposit{value: amt}();
        // the first hop pulls from the trader (ERC-20) or is paid from value/wrapped coins held for this call
        address payer = (tin == address(0) || wrapIn) ? address(this) : msg.sender;
        for (uint256 i; i < n; i++) {
            bool last = i == n - 1;
            address to = last && !unwrapOut && feeFromIn ? msg.sender : address(this);   // the output stays here only to pay a fee / unwrap / feed the next hop
            active = path[i].pm;
            amt = abi.decode(IPoolManager(path[i].pm).unlock(abi.encode(path[i].key, path[i].zeroForOne, uint128(amt), payer, to)), (uint256));
            active = address(0); payer = address(this);
        }
        out = amt;
        if (unwrapOut) IWETH(WHYPE).withdraw(out);
        if (!feeFromIn) { fee = out * FEE_BPS / 10_000; out -= fee; if (fee > 0) _pay(userOut, feeWallet, fee); }
        if (!(feeFromIn && !unwrapOut)) _pay(userOut, msg.sender, out);
        if (out < minOut) revert TooLittle(out, minOut);
        busy = false;
        emit Trade(msg.sender, wrapIn ? address(0) : tin, userOut, amountIn, out, fee, feeFromIn ? (payNative ? address(0) : tin) : userOut, n);
    }

    function unlockCallback(bytes calldata data) external returns (bytes memory) {
        if (msg.sender != active || active == address(0)) revert NotPoolManager();
        (PoolKey memory key, bool z, uint128 amt, address payer, address to) = abi.decode(data, (PoolKey, bool, uint128, address, address));
        IPoolManager pm = IPoolManager(msg.sender);
        int256 r = pm.swap(key, SwapParams(z, -int256(uint256(amt)), z ? 4295128740 : 1461446703485210103287273052203988822378723970341), "");
        int128 dIn = z ? int128(r >> 128) : int128(r); int128 dOut = z ? int128(r) : int128(r >> 128);
        if (dIn >= 0 || dOut <= 0 || uint256(uint128(-dIn)) != amt) revert Unexpected();   // whole input used, something out
        address tin = z ? key.currency0 : key.currency1; address tout = z ? key.currency1 : key.currency0;
        if (tin == address(0)) pm.settle{value: amt}();
        else { pm.sync(tin);
            if (payer == address(this)) { if (!IERC20(tin).transfer(address(pm), amt)) revert PayFailed(); }
            else if (!IERC20(tin).transferFrom(payer, address(pm), amt)) revert PayFailed();
            pm.settle(); }
        uint256 o = uint256(uint128(dOut)); pm.take(tout, to, o);
        return abi.encode(o);
    }

    function _pay(address coin, address to, uint256 v) private { if (coin == address(0)) _sendHype(to, v); else if (!IERC20(coin).transfer(to, v)) revert PayFailed(); }
    function _sendHype(address to, uint256 v) private { (bool ok,) = to.call{value: v}(""); if (!ok) revert PayFailed(); }

    /// HYPE arrives only from WHYPE (unwrap) or a pool manager (take), during a trade
    receive() external payable { if (!busy) revert Unexpected(); }
}
