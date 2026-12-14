import FormalDerivativeCollatz.PairReadout

/-! Distinct bounded coefficient tables cannot keep giving identical
observations of the unit errors, even when the errors do not repeat. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {u c d : ℕ → ℕ} {k r n : ℕ}

theorem PairSteps.readout_separation (hu : PairSteps u) (h0 : 0 < u 0)
    (hc : ∀ i < n, c i ≤ 8) (hd : ∀ i < n, d i ≤ 8)
    (hk : 19*(n+2) ≤ k+r) (hr : 64*u (k+n) ≤ 8^r)
    (he : ∀ j < r, shiftedTotal (pairBit u) c n (k+j) = shiftedTotal (pairBit u) d n (k+j)) :
    ∀ i < n, c i = d i := by
  have hb (e : ℕ → ℕ) (hh : ∀ i < n, e i ≤ 8) : shiftedTotal u e n k < 8^r := by
    have := hu.total_cap hh k
    have := hu.growth h0 k
    omega
  have ht := hu.readout_mod he
  rw [Nat.ModEq,Nat.mod_eq_of_lt (hb c hc),Nat.mod_eq_of_lt (hb d hd)] at ht
  have hf (j : ℕ) (hj : j ≤ r) : shiftedTotal u c n (k+j) = shiftedTotal u d n (k+j) := by
    induction j with
    | zero => exact ht
    | succ j ih =>
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      rw [← add_assoc,hu.readout,hu.readout,ih (by omega),he j hj]
  have hx := hf r le_rfl
  apply pairNumerator_nine hc hd
  exact le_antisymm
    (le_of_not_gt (fun h => hx.symm.not_lt ((hu.window_order h0 hd hc hk).mpr h)))
    (le_of_not_gt (fun h => hx.not_lt ((hu.window_order h0 hc hd hk).mpr h)))

theorem PairSteps.prefix_separation (hu : PairSteps u) (h0 : 0 < u 0)
    (hc : ∀ i < n, c i ≤ 8) (hd : ∀ i < n, d i ≤ 8)
    (hs : 64*(u 0+1) ≤ 8^r)
    (he : ∀ j < 19*(n+2)+r, shiftedTotal (pairBit u) c n j = shiftedTotal (pairBit u) d n j) :
    ∀ i < n, c i = d i := by
  apply hu.readout_separation h0 hc hd (k := 0) (r := 19*(n+2)+r) (by omega) _ (by simpa using he)
  have hm : u n ≤ 8^n*(u 0+1) := by
    have hx := (hu.sandwich 0 n).2
    rw [zero_add] at hx
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^n by positivity)
    rw [← mul_assoc,← mul_pow]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      (hx.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 9 ≤ 8*8) n)))
  rw [zero_add,pow_add]
  calc
    _ ≤ 64*(8^n*(u 0+1)) := Nat.mul_le_mul_left _ hm
    _ = 8^n*(64*(u 0+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hs

end FormalDerivativeCollatz
