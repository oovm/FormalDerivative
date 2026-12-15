import FormalDerivativeCollatz.CoupledSlopeFork

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem return_gain_negative {x p : ℕ} (hx : 0 < x) (hp : 0 < p)
    (he : shortcut^[p] x = x) : gain x p < 0 :=
  (return_gain_nonpos hx he).lt_of_ne fun h =>
    hp.ne' (gain_eq_clocks (h.trans (gain_zero x).symm)).1

theorem return_gain_laps {x p : ℕ} (he : shortcut^[p] x = x) (k : ℕ) :
    shortcut^[k*p] x = x ∧ gain x (k*p) = k * gain x p := by
  induction k with
  | zero => simp [gain_zero]
  | succ k ih =>
    rw [Nat.succ_mul, gain_add, ih.1, ih.2, iterate_add_apply, he, ih.1, Nat.cast_succ]
    exact ⟨rfl, by ring⟩

/-- Once the orbit repeats, the log derivative goes to minus infinity
uniformly across all phases of the eventual cycle. -/
theorem repeat_gain_decay {x : ℕ} (hx : 0 < x)
    (hi : ¬ Injective (fun r : ℕ => shortcut^[r] x)) (C : ℝ) :
    ∃ N : ℕ, ∀ t ≥ N, gain x t < C := by
  unfold Injective at hi
  push Not at hi
  obtain ⟨i, j, he, hn⟩ := hi
  obtain ⟨a, b, hab, hh⟩ : ∃ a b : ℕ, a < b ∧ shortcut^[b] x = shortcut^[a] x := by
    rcases hn.lt_or_gt with h|h
    · exact ⟨i, j, h, he.symm⟩
    exact ⟨j, i, h, he⟩
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have hp : 0 < p := by omega
  let z := shortcut^[a] x
  have hr : shortcut^[p] z = z := by rw [add_comm, iterate_add_apply] at hh; exact hh
  have hn' := return_gain_negative (shortcut_pos_iterate hx a) hp hr
  obtain ⟨m, _, hm⟩ := (range p).exists_max_image (gain z) ⟨0, mem_range.mpr hp⟩
  obtain ⟨K, hk⟩ := exists_nat_gt ((gain x a + gain z m - C) / (-gain z p))
  have hh' := (div_lt_iff₀ (neg_pos.mpr hn')).mp hk
  refine ⟨a+K*p, fun t ht => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ t by omega)
  have hkr : K ≤ r / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hl := mul_le_mul_of_nonpos_right (show (K:ℝ) ≤ ↑(r/p) by exact_mod_cast hkr) hn'.le
  have hm' := hm (r%p) (mem_range.mpr (Nat.mod_lt _ hp))
  obtain ⟨he', hg⟩ := return_gain_laps hr (r/p)
  rw [gain_add]
  change gain x a + gain z r < C
  conv_lhs => rhs; arg 2; rw [← Nat.div_add_mod r p, mul_comm p]
  rw [gain_add z, he', hg]
  change gain z p < 0 at hn'
  change (↑(r/p) : ℝ) * gain z p ≤ ↑K * gain z p at hl
  change gain x a + gain z m - C < ↑K * -gain z p at hh'
  linarith

end FormalDerivativeCollatz.Coupling
