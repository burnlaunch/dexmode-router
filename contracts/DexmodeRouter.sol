// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

struct PoolKey { address currency0; address currency1; uint24 fee; int24 tickSpacing; address hooks; }
struct SwapParams { bool zeroForOne; int256 amountSpecified; uint160 sqrtPriceLimitX96; }
interface IPoolManager {
    function unlock(bytes calldata data) external returns (bytes memory);
    function swap(PoolKey calldata key, SwapParams calldata params, bytes calldata hookData) external returns (int256);
    function sync(address currency) external;
    function settle() external payable returns (uint256);
    function take(address currency, address to, uint256 amount) external;
}
interface IERC20 { function transferFrom(address from, address to, uint256 amount) external returns (bool); }

/// @title dexmode router
/// @notice Exact-input swaps on Elysium's two Uniswap V4 pool managers, for the caller only.
///         A fixed 0.2% fee is taken in the pair coin (HYPE, WHYPE or KNTQ), never in the traded coin:
///         on buys from the coin paid in, on sells from the coin received. The fee goes straight to the fee wallet.
/// @dev    No owner, no admin, no upgrade, no pause. The fee and the fee wallet can never change.
///         Funds never stay in this contract: the pool manager pays the trader and the fee wallet directly.
contract DexmodeRouter {
    uint256 public constant FEE_BPS = 20;   // 0.2%
    address public constant WHYPE = 0xbA876237B0F021A6c6D852d6c26E107997cC5E81;
    address public constant KNTQ = 0xe45a355d9e9cAd2aD85F2d03E3eE3102A036acF0;
    address public constant PM_MAIN = 0xE2e105d3F7209A9DA11f83cCf3E7398a753823F1;    // Montra, Uniswap, Ascend and others
    address public constant PM_ELEOS = 0x5c54A7293D96B11a29A0256eE8dfdBC3059637Da;   // Eleos
    address public immutable feeWallet;

    address private active;   // the pool manager of the swap in progress; also the reentrancy lock

    error BadPoolManager(); error NoPairCoin(); error BadValue(); error Expired(); error Busy();
    error NotPoolManager(); error Unexpected(); error TooLittle(uint256 got, uint256 minOut); error PayFailed();

    event Trade(address indexed trader, address indexed tokenIn, address indexed tokenOut, uint256 amountIn, uint256 amountOut, uint256 fee, address feeCoin);

    constructor(address feeWallet_) { if (feeWallet_ == address(0)) revert Unexpected(); feeWallet = feeWallet_; }

    function isPairCoin(address c) public pure returns (bool) { return c == address(0) || c == WHYPE || c == KNTQ; }

    /// @param pm         PM_MAIN or PM_ELEOS
    /// @param amountIn   everything the trader pays, fee included (for HYPE: send exactly this as value)
    /// @param minOut     the least the trader accepts after the fee
    function swap(address pm, PoolKey calldata key, bool zeroForOne, uint128 amountIn, uint256 minOut, uint256 deadline)
        external payable returns (uint256 out)
    {
        if (active != address(0)) revert Busy();
        if (block.timestamp > deadline) revert Expired();
        if (pm != PM_MAIN && pm != PM_ELEOS) revert BadPoolManager();
        address tin = zeroForOne ? key.currency0 : key.currency1;
        address tout = zeroForOne ? key.currency1 : key.currency0;
        bool buy = isPairCoin(tin);                  // paying with the pair coin: fee from the input
        if (!buy && !isPairCoin(tout)) revert NoPairCoin();
        if (amountIn == 0 || msg.value != (tin == address(0) ? amountIn : 0)) revert BadValue();

        uint128 swapIn = amountIn; uint256 fee;
        if (buy) {
            fee = uint256(amountIn) * FEE_BPS / 10_000; swapIn = amountIn - uint128(fee);
            if (fee > 0) {
                if (tin == address(0)) { (bool ok,) = feeWallet.call{value: fee}(""); if (!ok) revert PayFailed(); }
                else if (!IERC20(tin).transferFrom(msg.sender, feeWallet, fee)) revert PayFailed();
            }
        }
        active = pm;
        (uint256 got, uint256 sellFee) = abi.decode(IPoolManager(pm).unlock(abi.encode(msg.sender, key, zeroForOne, swapIn, buy)), (uint256, uint256));
        active = address(0);
        out = got; if (!buy) fee = sellFee;
        if (out < minOut) revert TooLittle(out, minOut);
        emit Trade(msg.sender, tin, tout, amountIn, out, fee, buy ? tin : tout);
    }

    function unlockCallback(bytes calldata data) external returns (bytes memory) {
        if (msg.sender != active || active == address(0)) revert NotPoolManager();
        (address who, PoolKey memory key, bool z, uint128 amt, bool buy) = abi.decode(data, (address, PoolKey, bool, uint128, bool));
        IPoolManager pm = IPoolManager(msg.sender);
        int256 r = pm.swap(key, SwapParams(z, -int256(uint256(amt)), z ? 4295128740 : 1461446703485210103287273052203988822378723970341), "");
        int128 dIn = z ? int128(r >> 128) : int128(r); int128 dOut = z ? int128(r) : int128(r >> 128);
        if (dIn >= 0 || dOut <= 0 || uint256(uint128(-dIn)) != amt) revert Unexpected();   // whole input used, something out
        address tin = z ? key.currency0 : key.currency1; address tout = z ? key.currency1 : key.currency0;
        if (tin == address(0)) pm.settle{value: amt}();
        else { pm.sync(tin); if (!IERC20(tin).transferFrom(who, address(pm), amt)) revert PayFailed(); pm.settle(); }
        uint256 o = uint256(uint128(dOut)); uint256 fee;
        if (!buy) { fee = o * FEE_BPS / 10_000; if (fee > 0) pm.take(tout, feeWallet, fee); o -= fee; }
        pm.take(tout, who, o);
        return abi.encode(o, fee);
    }
}
