/-
  dexmode router v2 (DexmodeRouterV2.sol, 0x2F86C29f95582C6C6BA3c83152b2988E8Fc9655d on Elysium 99901)
  Lean model of `swap`, line by line, on a ledger of balances, and proofs of its money rules.

  Pools are arbitrary: each hop carries `run`, the pool's answer (input used, output) for any input,
  so every theorem holds whatever price, hook or tax a pool applies.
  Coins are standard: a transfer of v moves exactly v (no fee-on-transfer coins; see README).
-/
namespace Dexmode.RouterV2

abbrev Addr := Nat
abbrev Coin := Nat
abbrev Bal := Addr → Coin → Int

def HYPE : Coin := 0          -- native HYPE (address(0))
def WHYPE : Coin := 1         -- the WHYPE token, also the WHYPE contract's address
def KNTQ : Coin := 2
def PM_MAIN : Addr := 10
def PM_ELEOS : Addr := 11
def FEE_BPS : Int := 20       -- 0.2 %
def U128MAX : Int := 2 ^ 128 - 1

inductive Err | BadPoolManager | BadPath | NoPairCoin | BadValue | Expired | Unexpected | TooLittle | PayFailed
  deriving DecidableEq, Repr

structure Hop where
  pm : Addr
  cin : Coin
  cout : Coin
  run : Int → Int × Int

/-- move v of coin c from f to t (ledger update) -/
def tr (b : Bal) (f t : Addr) (c : Coin) (v : Int) : Bal :=
  fun a k => b a k - (if a = f ∧ k = c then v else 0) + (if a = t ∧ k = c then v else 0)

/-- a transfer that reverts when f lacks the balance (ERC-20 transfer / transferFrom / native send / pm.take) -/
def pay (b : Bal) (f t : Addr) (c : Coin) (v : Int) : Except Err Bal :=
  if 0 ≤ v ∧ v ≤ b f c then .ok (tr b f t c v) else .error .PayFailed

/-- unlockCallback: the pool must use exactly `amt` and give something; payer pays the pool manager, the pool manager pays `to` -/
def step (b : Bal) (h : Hop) (amt : Int) (payer to : Addr) : Except Err (Bal × Int) :=
  if (h.run amt).1 ≠ amt ∨ (h.run amt).2 ≤ 0 then .error .Unexpected else
  match pay b payer h.pm h.cin amt with
  | .error e => .error e
  | .ok b1 => match pay b1 h.pm to h.cout (h.run amt).2 with
    | .error e => .error e
    | .ok b2 => .ok (b2, (h.run amt).2)

/-- the hop loop: hop i>0 is paid by the router; every output goes to the router except the last, which goes to T -/
def chain (b : Bal) (payer : Addr) (amt : Int) (router T : Addr) : List Hop → Except Err (Bal × Int)
  | [] => .error .BadPath
  | [h] => step b h amt payer T
  | h :: h2 :: t => match step b h amt payer router with
    | .error e => .error e
    | .ok (b1, o) => chain b1 router o router T (h2 :: t)

def firstIn : List Hop → Coin
  | h :: _ => h.cin
  | [] => HYPE
def lastOut : List Hop → Coin
  | [h] => h.cout
  | _ :: t => lastOut t
  | [] => HYPE
def linked : List Hop → Bool
  | h :: h2 :: t => h2.cin == h.cout && linked (h2 :: t)
  | _ => true
def pmsOk (p : List Hop) : Bool := p.all (fun h => h.pm == PM_MAIN || h.pm == PM_ELEOS)
def isPair (c : Coin) : Bool := c == HYPE || c == WHYPE || c == KNTQ

structure Call where
  sender : Addr
  value : Int
  path : List Hop
  amountIn : Int
  minOut : Int
  deadline : Nat
  now : Nat
  wrapIn : Bool
  unwrapOut : Bool

/-- derived values, named as in the contract -/
def Call.tin (c : Call) := firstIn c.path
def Call.tout (c : Call) := lastOut c.path
def Call.payNative (c : Call) : Bool := c.tin == HYPE || c.wrapIn
def Call.feeFromIn (c : Call) : Bool := isPair c.tin
def Call.userOut (c : Call) : Coin := if c.unwrapOut then HYPE else c.tout
def Call.payCoin (c : Call) : Coin := if c.payNative then HYPE else c.tin
def Call.feeCoin (c : Call) : Coin := if c.feeFromIn then c.payCoin else c.userOut

def opt (cond : Bool) (f : Bal → Except Err Bal) (b : Bal) : Except Err Bal := if cond then f b else .ok b

def Call.valueDue (c : Call) : Int := if c.payNative then c.amountIn else 0
def Call.fee1 (c : Call) : Int := if c.feeFromIn then c.amountIn * FEE_BPS / 10000 else 0
def Call.amt (c : Call) : Int := c.amountIn - c.fee1
def Call.payer (router : Addr) (c : Call) : Addr := if c.payNative then router else c.sender
def Call.T (router : Addr) (c : Call) : Addr := if !c.unwrapOut && c.feeFromIn then c.sender else router
def Call.fee2 (c : Call) (o : Int) : Int := if !c.feeFromIn then o * FEE_BPS / 10000 else 0
def payFee1 (router feeW : Addr) (c : Call) (b : Bal) : Except Err Bal :=
  if c.payNative then pay b router feeW HYPE c.fee1 else pay b c.sender feeW c.tin c.fee1
def wrap (router : Addr) (amt : Int) (b : Bal) : Except Err Bal :=
  (pay b router WHYPE HYPE amt).map (fun b' => tr b' WHYPE router WHYPE amt)
def unwrap (router : Addr) (o : Int) (b : Bal) : Except Err Bal :=
  (pay b router WHYPE WHYPE o).bind (fun b' => pay b' WHYPE router HYPE o)
def badEnds (c : Call) : Bool := (c.wrapIn && c.tin != WHYPE) || (c.unwrapOut && c.tout != WHYPE)
def badLen (c : Call) : Prop := c.path.length = 0 ∨ c.path.length > 3 ∨ c.amountIn ≤ 0 ∨ c.amountIn > U128MAX
instance (c : Call) : Decidable (badLen c) := by unfold badLen; infer_instance

/-- swap(path, amountIn, minOut, deadline, wrapIn, unwrapOut) with msg.value = c.value; returns (balances, out, fee) -/
def swap (router feeW : Addr) (b0 : Bal) (c : Call) : Except Err (Bal × Int × Int) :=
  if c.now > c.deadline then .error .Expired else
  if badLen c then .error .BadPath else
  if !(pmsOk c.path) then .error .BadPoolManager else
  if !(linked c.path) then .error .BadPath else
  if badEnds c then .error .BadPath else
  if c.value ≠ c.valueDue then .error .BadValue else
  if !c.feeFromIn && !isPair c.tout then .error .NoPairCoin else
  -- msg.value arrives with the call
  match pay b0 c.sender router HYPE c.value with
  | .error e => .error e
  | .ok b1 =>
  -- fee from the input, in HYPE (from value) or pulled from the trader
  match opt (c.feeFromIn && decide (c.fee1 > 0)) (payFee1 router feeW c) b1 with
  | .error e => .error e
  | .ok b2 =>
  -- wrapIn: WHYPE.deposit{value: amt}
  match opt c.wrapIn (wrap router c.amt) b2 with
  | .error e => .error e
  | .ok b3 =>
  match chain b3 (c.payer router) c.amt router (c.T router) c.path with
  | .error e => .error e
  | .ok (b4, o) =>
  -- unwrapOut: WHYPE.withdraw(out)
  match opt c.unwrapOut (unwrap router o) b4 with
  | .error e => .error e
  | .ok b5 =>
  match opt (!c.feeFromIn && decide (c.fee2 o > 0)) (fun b => pay b router feeW c.userOut (c.fee2 o)) b5 with
  | .error e => .error e
  | .ok b6 =>
  match opt (!(c.feeFromIn && !c.unwrapOut)) (fun b => pay b router c.sender c.userOut (o - c.fee2 o)) b6 with
  | .error e => .error e
  | .ok b7 =>
  if o - c.fee2 o < c.minOut then .error .TooLittle else
  .ok (b7, o - c.fee2 o, c.fee1 + c.fee2 o)

/-! ## Lemmas -/

theorem tr_apply (b : Bal) (f t : Addr) (c : Coin) (v : Int) (a : Addr) (k : Coin) :
    tr b f t c v a k = b a k - (if a = f ∧ k = c then v else 0) + (if a = t ∧ k = c then v else 0) := rfl

theorem pay_ok {b b' : Bal} {f t : Addr} {c : Coin} {v : Int} (h : pay b f t c v = .ok b') :
    b' = tr b f t c v ∧ 0 ≤ v ∧ v ≤ b f c := by
  unfold pay at h; split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem step_ok {b b' : Bal} {h : Hop} {amt o : Int} {payer to : Addr}
    (hs : step b h amt payer to = .ok (b', o)) :
    o = (h.run amt).2 ∧ 0 < o ∧
    ∀ a k, a ≠ h.pm → b' a k = b a k - (if a = payer ∧ k = h.cin then amt else 0) + (if a = to ∧ k = h.cout then o else 0) := by
  unfold step at hs
  split at hs
  · cases hs
  · rename_i hc
    split at hs
    · cases hs
    · rename_i b1 hp1
      split at hs
      · cases hs
      · rename_i b2 hp2
        cases hs
        obtain ⟨rfl, -, -⟩ := pay_ok hp1
        obtain ⟨rfl, -, -⟩ := pay_ok hp2
        refine ⟨rfl, by omega, ?_⟩
        intro a k ha
        simp only [tr_apply]
        have n1 : ¬ (a = h.pm ∧ k = h.cin) := fun x => ha x.1
        have n2 : ¬ (a = h.pm ∧ k = h.cout) := fun x => ha x.1
        rw [if_neg n1, if_neg n2]
        omega

/-- the whole hop loop, for every address that is not a pool manager:
    the payer pays `amt` of the first coin, T receives `o` of the last coin, nothing else changes -/
theorem chain_ok : ∀ (p : List Hop) (b b' : Bal) (payer : Addr) (amt o : Int) (router T : Addr),
    chain b payer amt router T p = .ok (b', o) → linked p = true →
    0 < o ∧ ∀ a k, (∀ h ∈ p, a ≠ h.pm) →
      b' a k = b a k - (if a = payer ∧ k = firstIn p then amt else 0) + (if a = T ∧ k = lastOut p then o else 0)
  | [], _, _, _, _, _, _, _, hc, _ => by simp [chain] at hc
  | [h], b, b', payer, amt, o, router, T, hc, _ => by
    obtain ⟨-, ho, hd⟩ := step_ok hc
    exact ⟨ho, fun a k ha => hd a k (ha h (by simp))⟩
  | h :: h2 :: t, b, b', payer, amt, o, router, T, hc, hl => by
    unfold chain at hc
    split at hc
    · cases hc
    · rename_i b1 o1 hs
      have hl' : linked (h2 :: t) = true := by simp [linked] at hl; simp [hl]
      have hlink : h2.cin = h.cout := by simp [linked] at hl; exact hl.1
      obtain ⟨-, _, hd1⟩ := step_ok hs
      obtain ⟨ho, hd2⟩ := chain_ok (h2 :: t) b1 b' router o1 o router T hc hl'
      refine ⟨ho, fun a k ha => ?_⟩
      have e2 := hd2 a k (fun x hx => ha x (by simp [hx]))
      have e1 := hd1 a k (ha h (by simp))
      have fi : firstIn (h2 :: t) = h.cout := by simp [firstIn, hlink]
      have lo : lastOut (h :: h2 :: t) = lastOut (h2 :: t) := rfl
      have fi0 : firstIn (h :: h2 :: t) = h.cin := rfl
      rw [fi] at e2; rw [lo, e2, e1, fi0]
      omega

theorem opt_ok {c : Bool} {f : Bal → Except Err Bal} {b b' : Bal} (h : opt c f b = .ok b') :
    (c = true ∧ f b = .ok b') ∨ (c = false ∧ b' = b) := by
  unfold opt at h; cases c
  · right; simp at h; exact ⟨rfl, h.symm⟩
  · left; simp at h; exact ⟨rfl, h⟩

theorem map_ok {e : Except Err Bal} {g : Bal → Bal} {x : Bal} (h : e.map g = .ok x) : ∃ y, e = .ok y ∧ x = g y := by
  cases e with
  | error _ => cases h
  | ok y => exact ⟨y, rfl, by cases h; rfl⟩

theorem bind_ok {e : Except Err Bal} {g : Bal → Except Err Bal} {x : Bal} (h : e.bind g = .ok x) : ∃ y, e = .ok y ∧ g y = .ok x := by
  cases e with
  | error _ => cases h
  | ok y => exact ⟨y, rfl, h⟩

theorem not_pm_of_pmsOk {p : List Hop} (hp : pmsOk p = true) {a : Addr} (h1 : a ≠ PM_MAIN) (h2 : a ≠ PM_ELEOS) :
    ∀ h ∈ p, a ≠ h.pm := by
  intro h hm he; subst he
  have := List.all_eq_true.mp hp h hm
  simp at this; rcases this with e | e <;> simp_all

theorem tr_zero (b : Bal) (f t : Addr) (c : Coin) : tr b f t c 0 = b := by
  funext a k; simp [tr]

/-- an optional payment of v ≥ 0 that is skipped when v = 0 is the same as always paying (cond ? v : 0) -/
theorem optpay_ok {x : Bool} {v : Int} {f t : Addr} {cn : Coin} {b b' : Bal} (hv : 0 ≤ v)
    (h : opt (x && decide (v > 0)) (fun b => pay b f t cn v) b = .ok b') : b' = tr b f t cn (if x then v else 0) := by
  rcases opt_ok h with ⟨hc, hf⟩ | ⟨hc, rfl⟩
  · simp at hc; obtain ⟨rfl, -, -⟩ := pay_ok hf; simp [hc.1]
  · cases x <;> simp at hc ⊢
    · rw [tr_zero]
    · have : v = 0 := by omega
      subst this; rw [tr_zero]

theorem fee1_nonneg (c : Call) (h : 0 < c.amountIn) : 0 ≤ c.fee1 := by
  unfold Call.fee1 FEE_BPS; split <;> omega

theorem fee2_nonneg (c : Call) (o : Int) (h : 0 < o) : 0 ≤ c.fee2 o := by
  unfold Call.fee2 FEE_BPS; split <;> omega

/-! ## The money rules of `swap` -/

set_option maxHeartbeats 0 in
/-- **Exact balances.** After a successful trade, for every address except the two pool managers and the
    WHYPE contract: the trader paid exactly `amountIn` of the pay coin and received exactly `out` of the
    receive coin, the fee wallet received exactly `fee` of the fee coin, and nothing else moved —
    in particular the router keeps nothing. Holds for every pool behaviour and every path of 1 to 3 hops. -/
theorem swap_balances {router feeW : Addr} {b0 b' : Bal} {c : Call} {out fee : Int}
    (h : swap router feeW b0 c = .ok (b', out, fee))
    (hrs : router ≠ c.sender) (hrf : router ≠ feeW)
    (a : Addr) (k : Coin) (haW : a ≠ WHYPE) (ha1 : a ≠ PM_MAIN) (ha2 : a ≠ PM_ELEOS) :
    b' a k = b0 a k - (if a = c.sender ∧ k = c.payCoin then c.amountIn else 0)
      + (if a = c.sender ∧ k = c.userOut then out else 0)
      + (if a = feeW ∧ k = c.feeCoin then fee else 0) := by
  unfold swap at h
  split at h; · cases h
  split at h; · cases h
  rename_i hlen
  split at h; · cases h
  rename_i hpm
  split at h; · cases h
  rename_i hlk
  split at h; · cases h
  rename_i hwr
  split at h; · cases h
  rename_i hval
  split at h; · cases h
  rename_i hpair
  split at h; · cases h
  rename_i b1 hb1
  split at h; · cases h
  rename_i b2 hb2
  split at h; · cases h
  rename_i b3 hb3
  split at h; · cases h
  rename_i b4 o hb4
  split at h; · cases h
  rename_i b5 hb5
  split at h; · cases h
  rename_i b6 hb6
  split at h; · cases h
  rename_i b7 hb7
  split at h; · cases h
  rename_i hmin
  cases h
  have hpm' : pmsOk c.path = true := by simpa using hpm
  have hlk' : linked c.path = true := by simpa using hlk
  have hpos : 0 < c.amountIn := by unfold badLen at hlen; omega
  obtain ⟨ho, hd4⟩ := chain_ok _ _ _ _ _ _ _ _ hb4 hlk'
  have e4 := hd4 a k (not_pm_of_pmsOk hpm' ha1 ha2)
  obtain ⟨hb1', -, -⟩ := pay_ok hb1
  have hv : c.value = c.valueDue := by simpa using hval
  have hends : badEnds c = false := by simpa using hwr
  -- each step as an exact ledger update
  have s2 : b2 = if c.feeFromIn then (if c.payNative then tr b1 router feeW HYPE c.fee1 else tr b1 c.sender feeW c.tin c.fee1) else b1 := by
    have f0 := fee1_nonneg c hpos
    rcases opt_ok hb2 with ⟨hc, hf⟩ | ⟨hc, rfl⟩
    · simp at hc; unfold payFee1 at hf
      cases hn : c.payNative <;> simp [hn] at hf <;> obtain ⟨rfl, -, -⟩ := pay_ok hf <;> simp [hc.1]
    · cases hx : c.feeFromIn
      · simp
      · have hn : ¬ (c.fee1 > 0) := by simpa [hx] using hc
        have : c.fee1 = 0 := by omega
        cases c.payNative <;> simp [this, tr_zero]
  have s3 : b3 = if c.wrapIn then tr (tr b2 router WHYPE HYPE c.amt) WHYPE router WHYPE c.amt else b2 := by
    rcases opt_ok hb3 with ⟨hc, hf⟩ | ⟨hc, rfl⟩
    · unfold wrap at hf; obtain ⟨y, hy, rfl⟩ := map_ok hf; obtain ⟨rfl, -, -⟩ := pay_ok hy; simp [hc]
    · simp [hc]
  have s5 : b5 = if c.unwrapOut then tr (tr b4 router WHYPE WHYPE o) WHYPE router HYPE o else b4 := by
    rcases opt_ok hb5 with ⟨hc, hf⟩ | ⟨hc, rfl⟩
    · unfold unwrap at hf; obtain ⟨y, hy, hz⟩ := bind_ok hf; obtain ⟨rfl, -, -⟩ := pay_ok hy; obtain ⟨rfl, -, -⟩ := pay_ok hz; simp [hc]
    · simp [hc]
  have s6 := optpay_ok (fee2_nonneg c o ho) hb6
  have s7 : b' = if !(c.feeFromIn && !c.unwrapOut) then tr b6 router c.sender c.userOut (o - c.fee2 o) else b6 := by
    rcases opt_ok hb7 with ⟨hc, hf⟩ | ⟨hc, rfl⟩
    · obtain ⟨rfl, -, -⟩ := pay_ok hf; simp [hc]
    · simp [hc]
  have f1nn := fee1_nonneg c hpos
  have f2nn := fee2_nonneg c o ho
  subst s7 s6 s5 s3 s2 hb1'
  -- every case of the trade's shape, then every address / coin
  unfold Call.valueDue at hv
  unfold badEnds at hends
  -- kept as implications: once the case is fixed they become plain facts instead of being erased
  have hW1 : c.wrapIn = true → firstIn c.path = WHYPE := by
    intro hx; revert hends; simp [Call.tin, Call.tout, hx]; try (intros; simp_all)
  have hW2 : c.unwrapOut = true → lastOut c.path = WHYPE := by
    intro hx; revert hends; simp [Call.tin, Call.tout, hx]; try (intros; simp_all)
  -- outer definitions first, so nothing folded is left behind
  unfold Call.feeCoin Call.payCoin Call.userOut Call.payer Call.T Call.amt Call.fee1 Call.fee2 Call.payNative Call.feeFromIn Call.tin Call.tout at *
  -- the two flags become literal true / false everywhere (no hypothesis that a simp could erase)
  generalize hwg : c.wrapIn = wi at *
  generalize hug : c.unwrapOut = uo at *
  cases wi <;> cases uo <;> cases hp : isPair (firstIn c.path) <;> cases hn : (firstIn c.path == HYPE) <;>
    (try simp only [hp, hn, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, ite_true, ite_false, Bool.false_eq_true] at *) <;>
    (try simp only [tr_apply]) <;> (try rw [e4]) <;> (try simp only [tr_apply]) <;>
    by_cases ar : a = router <;> by_cases as : a = c.sender <;> by_cases af : a = feeW <;>
    by_cases k0 : k = HYPE <;> by_cases k1 : k = WHYPE <;> by_cases k2 : k = firstIn c.path <;> by_cases k3 : k = lastOut c.path <;>
    simp_all [HYPE, WHYPE, Call.userOut, Call.valueDue, Call.payNative, Call.payCoin, Call.feeCoin, Call.feeFromIn, Call.tin, Call.tout,
      Call.fee1, Call.fee2, FEE_BPS] <;> (first | omega | (exfalso; have := hval (fun h => k2 h.symm); omega))

end Dexmode.RouterV2
