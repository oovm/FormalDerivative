import FormalDerivativeCollatz.JoinPhase

/-! A forbidden interval between successive powers of three excludes
an entire displacement, with no upper bound on either clock. -/

namespace FormalDerivativeCollatz

open Function Real Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem joinError_small {ε : ℝ} (hε : 0 < ε) : ∃ p, joinError p < ε := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 31/32)
    (by norm_num : (31:ℝ)/32 < 1)
  have ht : Tendsto joinError atTop (𝓝 0) := by
    unfold joinError
    simpa only [mul_zero,zero_div] using ((hp.const_mul 3136).div_const 3)
  exact (ht.eventually (gt_mem_nhds hε)).exists

theorem forbidden_join_lag {a d : ℕ}
    (hl : 3^(a+1) < (2:ℕ)^(d+1)) (hu : (2:ℕ)^d < 3^(a+1)) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ v j, ¬ HighJoin n v d j := by
  have h₁ := Real.log_lt_log (by positivity : (0:ℝ) < 3^(a+1))
    (show (3:ℝ)^(a+1) < 2^(d+1) by exact_mod_cast hl)
  have h₂ := Real.log_lt_log (by positivity : (0:ℝ) < 2^d)
    (show (2:ℝ)^d < 3^(a+1) by exact_mod_cast hu)
  rw [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_add,Nat.cast_one] at h₁
  rw [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] at h₂
  obtain ⟨p,hp⟩ := joinError_small (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂))
  obtain ⟨he,he'⟩ := lt_min_iff.mp hp
  refine ⟨2*32^p,?_⟩
  intro n hn v j h
  have hv := h.entrance.2
  obtain ⟨lo,up⟩ := h.phase_window (show 32^p ≤ v by omega)
  unfold joinPhase at lo up
  rw [Real.log_div (by norm_num) (by norm_num)] at up
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  rcases lt_or_ge (oddSteps (j+d) n) (oddSteps j v + (a+1)) with hlt|hge
  · have hc : (oddSteps (j+d) n : ℝ) ≤ oddSteps j v + (a : ℝ) := by
      exact_mod_cast (show oddSteps (j+d) n ≤ oddSteps j v + a by omega)
    linarith only [mul_le_mul_of_nonneg_right hc h3.le,up,he]
  · have hc : (oddSteps j v : ℝ) + (a+1 : ℝ) ≤ oddSteps (j+d) n := by exact_mod_cast hge
    linarith only [mul_le_mul_of_nonneg_right hc h3.le,lo,he']

theorem no_high_join_lag_one :
    ∃ B : ℕ, ∀ n ≥ B, ∀ v j, ¬ HighJoin n v 1 j :=
  forbidden_join_lag (a := 0) (by decide) (by decide)

end FormalDerivativeCollatz
