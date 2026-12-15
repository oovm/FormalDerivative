import FormalDerivativeCollatz.CoupledLossCount

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Even without a first hit assumption, no positive input grows
    faster than doubling on an odd step. -/
theorem side_upper {v : ℕ} (hv : 0 < v) (j : ℕ) :
    2^j * shortcut^[j] v ≤ 4^oddSteps j v * v := by
  induction j with
  | zero => simp [oddSteps]
  | succ j ih =>
    have aux (u : ℕ) (hu : 0 < u) : 2*shortcut u ≤ 4^(u%2)*u := by
      rw [twice_shortcut]
      rcases Nat.mod_two_eq_zero_or_one u with h|h <;> rw [h] <;> norm_num <;> omega
    rw [pow_succ,iterate_succ_apply',oddSteps_succ,pow_add,mul_assoc]
    calc
      _ ≤ 2^j*(4^(shortcut^[j] v%2)*shortcut^[j] v) :=
        Nat.mul_le_mul_left _ (aux _ (shortcut_pos_iterate hv j))
      _ = 4^(shortcut^[j] v%2)*(2^j*shortcut^[j] v) := by ring
      _ ≤ 4^(shortcut^[j] v%2)*(4^oddSteps j v*v) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem side_clock_band {v k j : ℕ} (hl : 2^k ≤ v) (hu : v < 2^(k+1))
    (hh : shortcut^[j] v = 1) :
    k ≤ j ∧ j ≤ k + 2*oddSteps j v := by
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hl
  have h := side_envelope v j
  have h' := side_upper hv j
  rw [hh,mul_one] at h h'
  have he : 2^k ≤ 2^j := hl.trans ((Nat.le_mul_of_pos_left v (by positivity)).trans h)
  have hd : 2^j < 2^(2*oddSteps j v + (k+1)) := by
    rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide]
    exact lt_of_le_of_lt h' (Nat.mul_lt_mul_of_pos_left hu (by positivity))
  have hm := Nat.pow_le_pow_iff_right (by decide : 1 < 2) |>.mp he
  have hn := Nat.pow_lt_pow_iff_right (by decide : 1 < 2) |>.mp hd
  omega

/-- The cutoff is measured at the actual arrival time, not a common deadline. -/
def HighMiddle (d v : ℕ) : Prop :=
  ∃ j : ℕ, shortcut^[j] v = 1 ∧
    3^(j+2) < 2^(j/d) * (shortcut^[j] (9*v-1) + 1)

theorem high_middle_low_loss {v k d : ℕ} (hl : 2^k ≤ v) (hu : v < 2^(k+1))
    (hd : 2 < d) (hb : HighMiddle d v) : pairedLoss v k ≤ k/(d-2) := by
  obtain ⟨j,hh,hx⟩ := hb
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hl
  have hlt : pairedLoss v j < j/d :=
    lt_of_not_ge (fun h => hx.not_ge (height_from_loss hv hh h))
  obtain ⟨h₁,h₂⟩ := side_clock_band hl hu hh
  have hm := paired_loss_mono v h₁
  have hu' : oddSteps j v ≤ pairedLoss v j := by unfold pairedLoss; omega
  have hmul := (Nat.mul_le_mul_right d hlt.le).trans (Nat.div_mul_le_self j d)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d-2)).mpr
  apply le_trans (Nat.mul_le_mul_right _ hm)
  rw [Nat.mul_sub]
  omega

open scoped Classical in
theorem high_middle_count (q k d : ℕ) (hd : 2 < d) (hq : 1 ≤ q) :
    ((range (2^k)).filter (fun t => HighMiddle d (2^k+t))).card * q^(2*k-k/(d-2)) ≤
      (q^2+1)^k := by
  classical
  apply le_trans _ (low_loss_count q k (2^k) (k/(d-2)) (by positivity) hq)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro t ht
  obtain ⟨ht,hb⟩ := mem_filter.mp ht
  have := mem_range.mp ht
  exact mem_filter.mpr ⟨ht,high_middle_low_loss (by omega) (by rw [pow_succ]; omega) hd hb⟩

end FormalDerivativeCollatz.Coupling
