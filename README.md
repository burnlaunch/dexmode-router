# dexmode router

The swap router behind [dexmode.xyz](https://dexmode.xyz) on Elysium (chain 99901), with machine-checked Lean 4 proofs of what it does.

| | |
|---|---|
| Router v2 | [`0x2F86C29f95582C6C6BA3c83152b2988E8Fc9655d`](https://elysium.kinetiq.xyz/explorer/address/0x2F86C29f95582C6C6BA3c83152b2988E8Fc9655d) |
| Source verification | Sourcify, exact match ([view](https://repo.sourcify.dev/99901/0x2F86C29f95582C6C6BA3c83152b2988E8Fc9655d)) |
| Compiler | solc 0.8.28 |

## What the router does

- Exact-input swaps through 1 to 3 Uniswap V4 pools on Elysium's two pool managers, in one transaction (for example HYPE → KNTQ → coin)
- Wraps HYPE into WHYPE before the first pool and unwraps after the last, when needed
- Takes a fixed **0.2% fee, once per trade**, only in the pair coin (HYPE, WHYPE or KNTQ), sent straight to the fee wallet
- Every trade has a deadline and a minimum output: if the pools give back less than `minOut`, the whole trade reverts
- No owner, no admin, no upgrade, no pause. The fee and fee wallet can never change. Nothing is left in the contract between transactions

## Files

```
contracts/
  DexmodeRouterV2.sol   the deployed router
  DexmodeRouter.sol     shared Uniswap V4 types it imports
  Quoter.sol            quote code, never deployed: run inside eth_call to price a trade before it is sent
proofs/
  DexmodeProofs/RouterV2.lean        the router modelled line by line, and swap_balances
  DexmodeProofs/RouterV2Rules.lean   the rules every successful trade obeys
  DexmodeProofs/Quoter.lean          the quoter modelled and proven
```

## What is proven

For any pools (a pool is modelled as any function, so the proofs hold whatever the pools do):

- **swap_rules**: a trade that went through had a live deadline, 1 to 3 hops, only Elysium's two pool managers, hops that connect, the right `msg.value` and a pair coin at one end. The trader got at least `minOut`, and the fee is exactly 0.2% (rounded down) of the pair-coin side, taken once
- **router_keeps_nothing**: after a trade the router holds exactly what it held before
- **trader_exact**: the trader's balances change by exactly the input paid and the output received
- **fee_wallet_exact**: the fee wallet receives exactly the fee, nothing more
- **others_untouched**: every other address keeps every balance. Only the trader, the fee wallet, WHYPE (when wrapping) and the two pool managers (which hold the pools) can change
- **quote_is_trade** (Quoter): with the pool in the same state, the router's hop succeeds exactly when the quote says the whole input is used and something comes out, and then pays exactly the quoted amount
- **q_exact** and **q_passes_errors** (Quoter): a quote is the pool's own answer, and if the pool reverts the quote reverts with the same error, so it never invents numbers

The proofs use Lean 4 core only (no Mathlib), contain no `sorry`, and rely only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Model assumption:** coins are standard ERC-20s. A coin that takes a tax on transfer is outside the model.

## Check the proofs yourself

```
cd proofs
lake build
```

Lean 4.36.0 (set in `lean-toolchain`). The build takes a few minutes; `RouterV2` is the slow one.

## License

MIT
