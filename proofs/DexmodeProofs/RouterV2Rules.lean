import DexmodeProofs.RouterV2
/-! Consequences of `swap_balances`, plus the checks every successful trade passed. -/
namespace Dexmode.RouterV2

/-- the checks: a trade that went through had a live deadline, 1 to 3 hops, only Elysium's two pool managers,
    hops that connect, the right msg.value, and a pair coin at one end; its trader got at least `minOut`,
    and the fee is exactly 0.2 % (rounded down) of the pair-coin side, taken once -/
theorem swap_rules {router feeW : Addr} {b0 b' : Bal} {c : Call} {out fee : Int}
    (h : swap router feeW b0 c = .ok (b', out, fee)) :
    c.now ≤ c.deadline ∧ 1 ≤ c.path.length ∧ c.path.length ≤ 3 ∧ 0 < c.amountIn ∧
    pmsOk c.path = true ∧ linked c.path = true ∧ c.value = c.valueDue ∧
    (c.feeFromIn = true ∨ isPair c.tout = true) ∧
    c.minOut ≤ out ∧
    ∃ gross, 0 < gross ∧
      (c.feeFromIn = true → fee = c.amountIn * 20 / 10000) ∧
      (c.feeFromIn = false → fee = gross * 20 / 10000 ∧ out + fee = gross) ∧
      0 ≤ fee ∧ fee * 10000 ≤ 20 * (if c.feeFromIn then c.amountIn else gross) := by
  unfold swap at h
  split at h; · cases h
  rename_i hdl
  split at h; · cases h
  rename_i hlen
  split at h; · cases h
  rename_i hpm
  split at h; · cases h
  rename_i hlk
  split at h; · cases h
  split at h; · cases h
  rename_i hval
  split at h; · cases h
  rename_i hpair
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i b4 o hb4
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hmin
  cases h
  have hlk' : linked c.path = true := by simpa using hlk
  obtain ⟨ho, -⟩ := chain_ok _ _ _ _ _ _ _ _ hb4 hlk'
  unfold badLen at hlen
  refine ⟨by omega, by omega, by omega, by omega, by simpa using hpm, hlk', by simpa using hval, ?_, by omega, o, ho, ?_⟩
  · cases hf : c.feeFromIn <;> simp_all
  · unfold Call.fee1 Call.fee2 FEE_BPS
    cases hf : c.feeFromIn <;> simp <;> refine ⟨?_, ?_⟩ <;> (try constructor) <;> omega

/-- the router keeps nothing: its balance of every coin is the same after every trade -/
theorem router_keeps_nothing {router feeW : Addr} {b0 b' : Bal} {c : Call} {out fee : Int}
    (h : swap router feeW b0 c = .ok (b', out, fee)) (hrs : router ≠ c.sender) (hrf : router ≠ feeW)
    (hrW : router ≠ WHYPE) (hr1 : router ≠ PM_MAIN) (hr2 : router ≠ PM_ELEOS) (k : Coin) :
    b' router k = b0 router k := by
  have := swap_balances h hrs hrf router k hrW hr1 hr2
  simp [hrs, hrf] at this; exact this

/-- the trader pays exactly `amountIn` of the pay coin and receives exactly `out` of the receive coin, nothing else -/
theorem trader_exact {router feeW : Addr} {b0 b' : Bal} {c : Call} {out fee : Int}
    (h : swap router feeW b0 c = .ok (b', out, fee)) (hrs : router ≠ c.sender) (hrf : router ≠ feeW) (hsf : c.sender ≠ feeW)
    (hsW : c.sender ≠ WHYPE) (hs1 : c.sender ≠ PM_MAIN) (hs2 : c.sender ≠ PM_ELEOS) (k : Coin) :
    b' c.sender k = b0 c.sender k - (if k = c.payCoin then c.amountIn else 0) + (if k = c.userOut then out else 0) := by
  have := swap_balances h hrs hrf c.sender k hsW hs1 hs2
  simp [hsf] at this; exact this

/-- the fee wallet receives exactly `fee` of the fee coin, nothing else -/
theorem fee_wallet_exact {router feeW : Addr} {b0 b' : Bal} {c : Call} {out fee : Int}
    (h : swap router feeW b0 c = .ok (b', out, fee)) (hrs : router ≠ c.sender) (hrf : router ≠ feeW) (hsf : c.sender ≠ feeW)
    (hfW : feeW ≠ WHYPE) (hf1 : feeW ≠ PM_MAIN) (hf2 : feeW ≠ PM_ELEOS) (k : Coin) :
    b' feeW k = b0 feeW k + (if k = c.feeCoin then fee else 0) := by
  have := swap_balances h hrs hrf feeW k hfW hf1 hf2
  simp [Ne.symm hsf] at this; exact this

/-- nobody else is touched: every other address keeps every balance -/
theorem others_untouched {router feeW : Addr} {b0 b' : Bal} {c : Call} {out fee : Int}
    (h : swap router feeW b0 c = .ok (b', out, fee)) (hrs : router ≠ c.sender) (hrf : router ≠ feeW)
    (a : Addr) (has : a ≠ c.sender) (haf : a ≠ feeW) (haW : a ≠ WHYPE) (ha1 : a ≠ PM_MAIN) (ha2 : a ≠ PM_ELEOS) (k : Coin) :
    b' a k = b0 a k := by
  have := swap_balances h hrs hrf a k haW ha1 ha2
  simp [has, haf] at this; exact this

end Dexmode.RouterV2
