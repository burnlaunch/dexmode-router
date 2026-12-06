// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;
import { PoolKey, SwapParams, IPoolManager } from "./DexmodeRouter.sol";
/// Never deployed: dexmode puts this code at a dummy address inside eth_call (state override) to price a trade.
/// q() swaps `amt` exact-in and, if `back`, swaps the result straight back (round trip = honeypot/tax check), then reverts with the numbers.
contract Quoter {
    error Res(uint256 usedIn, uint256 out, uint256 backOut);
    function q(address pm, PoolKey calldata k, bool z, uint128 amt, bool back) external returns (uint256 usedIn, uint256 out, uint256 backOut) {
        try IPoolManager(pm).unlock(abi.encode(k, z, amt, back)) { } catch (bytes memory r) {
            if (r.length == 100 && bytes4(r) == Res.selector) { assembly { usedIn := mload(add(r, 36)) out := mload(add(r, 68)) backOut := mload(add(r, 100)) } return (usedIn, out, backOut); }
            assembly { revert(add(r, 32), mload(r)) }
        }
    }
    function one(IPoolManager pm, PoolKey memory k, bool z, uint256 amt) internal returns (uint256 i, uint256 o) {
        int256 r = pm.swap(k, SwapParams(z, -int256(amt), z ? 4295128740 : 1461446703485210103287273052203988822378723970341), "");
        int128 dIn = z ? int128(r >> 128) : int128(r); int128 dOut = z ? int128(r) : int128(r >> 128);
        i = dIn < 0 ? uint256(uint128(-dIn)) : 0; o = dOut > 0 ? uint256(uint128(dOut)) : 0;
    }
    function unlockCallback(bytes calldata d) external returns (bytes memory) {
        (PoolKey memory k, bool z, uint128 amt, bool back) = abi.decode(d, (PoolKey, bool, uint128, bool));
        (uint256 i, uint256 o) = one(IPoolManager(msg.sender), k, z, amt); uint256 b;
        if (back && o > 0) (, b) = one(IPoolManager(msg.sender), k, !z, o);
        revert Res(i, o, b);
    }
}
