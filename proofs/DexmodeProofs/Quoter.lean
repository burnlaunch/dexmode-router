/-!
# dexmode Quoter (router/src/Quoter.sol), modelled and proven

The Quoter is never deployed: dexmode places its code at a dummy address inside `eth_call` and calls `q`.
`q` asks the pool manager to `unlock`; the callback swaps `amt` exact-in (and, if `back`, swaps the result straight back,
the honeypot / tax round trip) and then **always reverts** with `Res(usedIn, out, backOut)`. `q` catches that revert and
returns the three numbers; any other revert is passed on unchanged.

What is modelled exactly:
* the packed Uniswap V4 `BalanceDelta` (amount0 in the high 128 bits, amount1 in the low 128 bits, two's complement)
  and the decoding `int128(r >> 128)` / `int128(r)` (`>>` on int256 is an arithmetic shift = floor division);
* `one`, `unlockCallback` and `q`, line by line;
* the hop of `DexmodeRouterV2.unlockCallback`, to compare quote and trade.

Pools are arbitrary: a pool is any function from (state, direction, amount) to (delta, new state) or a revert.
Assumption: the pool manager passes a callback's revert data up unchanged (Uniswap V4 does).
-/

namespace Dexmode.Quoter

/-- 2^128 -/
def P : Nat := 340282366920938463463374607431768211456

/-- `int128(x)`: the low 128 bits read as a signed number -/
def i128 (x : Int) : Int := Int.bmod x P

/-- fits in int128 -/
def fits (x : Int) : Prop := -(170141183460469231731687303715884105728 : Int) ≤ x ∧ x < 170141183460469231731687303715884105728

/-- V4 `toBalanceDelta(a0, a1)` = `(a0 << 128) | uint128(a1)` as an int256 -/
def pack (a0 a1 : Int) : Int := a0 * (P : Int) + a1 % (P : Int)

/-- `int128(r >> 128)` -/
def hi (r : Int) : Int := i128 (r / (P : Int))
/-- `int128(r)` -/
def lo (r : Int) : Int := i128 r

theorem i128_fits {x : Int} (h : fits x) : i128 x = x := by
  unfold i128 Int.bmod P; unfold fits at h; dsimp only; split <;> omega

theorem lo_pack {a0 a1 : Int} (h : fits a1) : lo (pack a0 a1) = a1 := by
  unfold lo i128 pack Int.bmod P; unfold fits at h; dsimp only; split <;> omega

theorem hi_pack {a0 a1 : Int} (h : fits a0) : hi (pack a0 a1) = a0 := by
  unfold hi i128 pack Int.bmod P; unfold fits at h; dsimp only; split <;> omega

/-- the pool's delta for the coin going in / coming out, for direction `z` (true = coin0 in) -/
def dIn (z : Bool) (r : Int) : Int := if z then hi r else lo r
def dOut (z : Bool) (r : Int) : Int := if z then lo r else hi r

/-- **Right halves.** For a real V4 delta of (amount0, amount1): selling coin0 reads amount0 as the input side and
    amount1 as the output side, and the other way round when selling coin1. -/
theorem decode_ok {a0 a1 : Int} (h0 : fits a0) (h1 : fits a1) (z : Bool) :
    dIn z (pack a0 a1) = (if z then a0 else a1) ∧ dOut z (pack a0 a1) = (if z then a1 else a0) := by
  cases z <;> simp [dIn, dOut, hi_pack h0, lo_pack h1]

/-- `one`: (coins used, coins out), negatives clamped to 0 exactly as the Solidity does -/
def one (z : Bool) (r : Int) : Int × Int :=
  (if dIn z r < 0 then -dIn z r else 0, if dOut z r > 0 then dOut z r else 0)

/-- a pool: from its state, a direction and an amount, either a revert (with its data) or a delta and the new state -/
def Pool (S : Type) := S → Bool → Int → Except String (Int × S)

/-- what a call can end in: the `Res` error, any other revert data, or success -/
inductive Rev where
  | res (usedIn out backOut : Int)
  | other (data : String)

/-- `unlockCallback`: it can only revert. Either the pool reverts (passed up), or it reverts with `Res`. -/
def callback {S} (pool : Pool S) (s : S) (z : Bool) (amt : Int) (back : Bool) : Rev :=
  match pool s z amt with
  | .error e => .other e
  | .ok (r, s1) =>
    let i := (one z r).1; let o := (one z r).2
    if back && decide (o > 0) then
      match pool s1 (!z) o with
      | .error e => .other e
      | .ok (r2, _) => .res i o (one (!z) r2).2
    else .res i o 0

/-- `q`: returns the numbers of `Res`, re-reverts with anything else (the unlock can never succeed: the callback always reverts) -/
def q {S} (pool : Pool S) (s : S) (z : Bool) (amt : Int) (back : Bool) : Except String (Int × Int × Int) :=
  match callback pool s z amt back with
  | .res i o b => .ok (i, o, b)
  | .other e => .error e

theorem one_nonneg (z : Bool) (r : Int) : 0 ≤ (one z r).1 ∧ 0 ≤ (one z r).2 := by
  unfold one; constructor <;> split <;> omega

/-- **Quotes are never negative.** -/
theorem q_nonneg {S} {pool : Pool S} {s : S} {z : Bool} {amt : Int} {back : Bool} {i o b : Int}
    (h : q pool s z amt back = .ok (i, o, b)) : 0 ≤ i ∧ 0 ≤ o ∧ 0 ≤ b := by
  unfold q callback at h
  cases hp : pool s z amt with
  | error e => simp [hp] at h
  | ok v =>
    obtain ⟨r, s1⟩ := v
    have hn := one_nonneg z r
    rw [hp] at h; dsimp only at h
    by_cases hb : (back && decide ((one z r).2 > 0)) = true
    · rw [if_pos hb] at h
      cases hp2 : pool s1 (!z) (one z r).2 with
      | error e => simp [hp2] at h
      | ok w =>
        obtain ⟨r2, s2⟩ := w; simp [hp2] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hn.1, hn.2, (one_nonneg (!z) r2).2⟩
    · rw [if_neg hb] at h; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨hn.1, hn.2, Int.le_refl 0⟩

/-- **The quote is the pool's own answer.** If the first swap returns delta `r` (and the way back returns `r2`), `q`
    returns exactly the decoded numbers; the way back runs only when asked and only when something came out. -/
theorem q_exact {S} {pool : Pool S} {s s1 s2 : S} {z : Bool} {amt r r2 : Int} {back : Bool}
    (h1 : pool s z amt = .ok (r, s1)) (h2 : pool s1 (!z) (one z r).2 = .ok (r2, s2)) :
    q pool s z amt back = .ok ((one z r).1, (one z r).2, if back && decide ((one z r).2 > 0) then (one (!z) r2).2 else 0) := by
  unfold q callback; rw [h1]; dsimp only
  by_cases hb : (back && decide ((one z r).2 > 0)) = true
  · rw [if_pos hb, if_pos hb, h2]
  · rw [if_neg hb, if_neg hb]

/-- **No invented numbers.** If the pool reverts, `q` reverts with the same data. -/
theorem q_passes_errors {S} {pool : Pool S} {s : S} {z : Bool} {amt : Int} {back : Bool} {e : String}
    (h : pool s z amt = .error e) : q pool s z amt back = .error e := by
  unfold q callback; rw [h]

/-- the hop of `DexmodeRouterV2.unlockCallback`: reverts `Unexpected` unless the whole input was used and something
    came out; otherwise takes `o = dOut` -/
def routerHop {S} (pool : Pool S) (s : S) (z : Bool) (amt : Int) : Except String Int :=
  match pool s z amt with
  | .error e => .error e
  | .ok (r, _) => if dIn z r ≥ 0 || dOut z r ≤ 0 || -dIn z r != amt then .error "Unexpected" else .ok (dOut z r)

/-- **Quote = trade.** With the pool in the same state, the router's hop succeeds exactly when the quote says the whole
    input is used and something comes out, and then it pays exactly the quoted `out`. -/
theorem quote_is_trade {S} {pool : Pool S} {s : S} {z : Bool} {amt : Int} {i o b : Int} (ha : 0 < amt)
    (hq : q pool s z amt false = .ok (i, o, b)) :
    (i = amt ∧ 0 < o → routerHop pool s z amt = .ok o) ∧
    (¬ (i = amt ∧ 0 < o) → routerHop pool s z amt = .error "Unexpected") := by
  unfold q callback at hq; unfold routerHop
  cases hp : pool s z amt with
  | error e => simp [hp] at hq
  | ok v =>
    obtain ⟨r, s1⟩ := v
    simp [hp] at hq; obtain ⟨rfl, rfl, -⟩ := hq
    dsimp only; unfold one
    generalize dIn z r = x; generalize dOut z r = y
    constructor <;> intro hh <;> by_cases c1 : x < 0 <;> by_cases c2 : 0 < y <;> by_cases c3 : -x = amt <;>
      simp_all <;> omega

end Dexmode.Quoter
