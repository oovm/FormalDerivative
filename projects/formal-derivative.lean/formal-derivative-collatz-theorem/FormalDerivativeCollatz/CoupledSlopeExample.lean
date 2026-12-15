import FormalDerivativeCollatz.CoupledSlopeTargets

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem shadow_slope_positive {n k t : ℕ} (hd : 8^k ∣ n+5) (ht : t ≤ 3*k)
    (hp : 0 < t) : 0 < gain n t := by
  have hh := shadow_rate hd ht
  have hl : 2^t < 3^oddSteps t n := by
    by_contra! hn
    have h := Nat.pow_le_pow_left hn 3
    rw [← pow_mul, ← pow_mul, mul_comm _ 3, mul_comm t 3] at h
    have hb := (Nat.pow_le_pow_right (by decide : 0 < 3) hh).trans h
    rw [pow_mul, pow_mul] at hb
    exact hb.not_gt (Nat.pow_lt_pow_left (by decide) hp.ne')
  rw [← gain_zero n, lt_iff_not_ge, gain_le_iff_products]
  simpa [oddSteps] using hl

private theorem detour_factor {E : ℕ} (he : 4 ≤ E) : 4*2^E < 3^E := by
  induction E, he using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ 2, pow_succ 3]; omega

/-- Long noncontracting prefixes and an arbitrarily strong derivative
improvement can coexist. The latter first meets the main path at step four. -/
theorem root_shadow_competition (E k B : ℕ) (he : 4 ≤ E) (hk : 2 ≤ k) :
    ∃ n v : ℕ, B < n ∧ 3 ∣ n ∧ 0 < v ∧ v < n ∧
      (∀ t : ℕ, 0 < t → t ≤ 3*k → 0 < gain n t ∧ n ≤ shortcut^[t] n) ∧
      FreshMeeting n 4 v (E+6) ∧ oddSteps 4 n = 3 ∧ oddSteps (E+6) v = 3+E ∧
      gain n 4 < gain v (E+6) := by
  obtain ⟨n, w, hn, hd, hw⟩ := root_shadow_parameters E k B
  have h₄ : 16 ∣ n+5 := (show 16 ∣ 8^2 by decide).trans ((pow_dvd_pow 8 hk).trans hd)
  obtain ⟨ha, hv, hl, _, _, ho, _⟩ := root_minimum h₄ he hw
  obtain ⟨d, hd'⟩ : ∃ d : ℕ, n = 11+16*d := ⟨n/16, by omega⟩
  have hr := (root_entry d).2.1
  rw [← hd'] at hr
  refine ⟨n, _, hn, ha, hv, hl, fun t ht ht' =>
    ⟨shadow_slope_positive hd ht' ht, (shadow_prefix_minimum hd ht').1⟩,
    root_minimum_fresh h₄ he hw, hr, ho, ?_⟩
  have hh := detour_factor he
  rw [lt_iff_not_ge, gain_le_iff_products, ho, hr, pow_add, pow_add]
  norm_num
  omega

end FormalDerivativeCollatz.Coupling
