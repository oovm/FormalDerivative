import FormalDerivativeRiemann.DedekindTerminalPrimes

/-! The terminal positive block is sublinear, but larger than every
fixed sublinear power. This is a statement about the actual number field. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset Complex Filter Topology Asymptotics
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem terminalMass_lower :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/4 < Real.log N * terminalMass K N := by
  have h := splitTheta_mean K
  have h' := h.comp (Nat.tendsto_div_const_atTop (by decide : (2:ℕ) ≠ 0))
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1)),
    h'.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 5/4)),eventually_ge_atTop 2]
    with N hn hm hN
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp' : 0 < ((N/2:ℕ):ℝ) := by exact_mod_cast (show 0 < N/2 by omega)
  have hhalf : ((N/2:ℕ):ℝ) * 2 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 2
  have hlow := (lt_div_iff₀ hp).mp hn
  have hupp := (div_lt_iff₀ hp').mp hm
  change splitTheta K (N/2) < 5/4 * ((N/2:ℕ):ℝ) at hupp
  calc
    (N:ℝ)/4 < splitTheta K N - splitTheta K (N/2) := by linarith only [hlow,hupp,hhalf]
    _ ≤ _ := by
      rw [terminalMass_log,terminalMass,Finset.mul_sum]
      refine sum_le_sum fun p hmem => ?_
      obtain ⟨hpr,_,hle⟩ := terminalPrime_mem.mp hmem
      exact mul_le_mul_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (Nat.cast_le.mpr hle)) (norm_nonneg _)

theorem terminalMass_exceeds {a : ℝ} (ha : a < 1) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * (N:ℝ)^a < terminalMass K N := by
  have h := ((isLittleO_log_rpow_atTop (sub_pos.mpr ha)).const_mul_left C).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1/4),terminalMass_lower K,
    eventually_gt_atTop 1] with N hlog hlo hN
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans hn
  change ‖C * Real.log N‖ ≤ 1/4 * ‖(N:ℝ)^(1-a)‖ at hlog
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),Real.norm_eq_abs] at hlog
  have hmul := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hlog)
    (Real.rpow_nonneg hp.le a)
  rw [mul_assoc (1/4:ℝ),← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at hmul
  apply lt_of_mul_lt_mul_left _ (Real.log_pos hn).le
  linarith only [hmul,hlo]

end FormalDerivativeRiemann.Dedekind
