import FormalDerivativeRiemann.DedekindHitWeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 窗口下端带来的几何衰减快于固定增量的误差尺度
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def valueBase (c : ℝ) : ℝ := Real.exp (Real.log 2 / (c+2))

theorem valueBase_dominates {c g : ℝ} (hc : 12 ≤ c) (hg : g < 1/2) :
    c-1+g < valueBase c * (c-1) := by
  have h₁ : 0 < c+2 := by linarith
  have h₂ : 0 < c-1 := by linarith
  have h₃ : (1:ℝ)/2 < Real.log 2 / (c+2) * (c-1) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ h₁]
    nlinarith [Real.log_two_gt_d9]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (Real.log 2/(c+2))) h₂.le
  unfold valueBase
  linarith

theorem extra_loss_budget {c g h A : ℝ} (hc : 12 ≤ c) (hg : 0 < g)
    (hgh : g < h) (hh : h < 1/2) :
    ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1+h)^(n+1) +
      A/(valueBase c)^n * (n.factorial/(c-1)^(n+1)) ≤ n.factorial/(c-1+g)^(n+1) := by
  have hu : 0 < c-1 := by linarith
  have hv : 0 < c-1+g := by linarith
  have hw : 0 < c-1+h := by linarith
  have hb : 0 < valueBase c := Real.exp_pos _
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hv.le hw.le)
    ((div_lt_one hw).mpr (by linarith))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hv.le (by positivity : 0 ≤ valueBase c * (c-1)))
    ((div_lt_one (by positivity : 0 < valueBase c * (c-1))).mpr
      (valueBase_dominates hc (hgh.trans hh)))
  have he := (ha.add (ht.const_mul (A * valueBase c))).comp (tendsto_add_atTop_nat 1)
  filter_upwards [he.eventually (gt_mem_nhds
    (show (0:ℝ) + A * valueBase c * 0 < 1 by simp))] with n hn
  have hr : ((c-1+g)/(c-1+h))^(n+1) +
      A * valueBase c * ((c-1+g)/(valueBase c*(c-1)))^(n+1) ≤ 1 := le_of_lt hn
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (by positivity : 0 ≤ (n.factorial:ℝ)/(c-1+g)^(n+1)) hr)
  rw [div_pow,div_pow,mul_pow,pow_succ (valueBase c) n]
  field_simp

end FormalDerivativeRiemann.Dedekind
