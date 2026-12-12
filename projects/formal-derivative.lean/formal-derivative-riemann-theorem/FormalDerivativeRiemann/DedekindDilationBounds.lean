import FormalDerivativeRiemann.DedekindCauchyBox

/-!
# 固定尺度：竖边比较模长，横边只需在两个高度中选择一个
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem dilationFactor_eq_sub_pow {q : ℕ} (hq : 1 < q) (s : ℂ) :
    dilationFactor q s = 1 - (q : ℂ) ^ (1 - s) := by
  have hn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dilationFactor, cpow_sub _ _ hn, cpow_one, ← mul_div_assoc, mul_one]

theorem dilationFactor_vertical {q : ℕ} (hq : 1 < q) {s : ℂ}
    (hs : s.re = 1/4 ∨ s.re = 9/4) :
    1/4 ≤ ‖dilationFactor q s‖ := by
  have h₂ : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have h₁ : (1:ℝ) ≤ q := by linarith
  rw [dilationFactor_eq_sub_pow hq]
  rcases hs with hs | hs
  · rw [norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_natCast_cpow_of_pos (by omega), sub_re, one_re, hs, norm_one]
    have hl : 5/4 ≤ Real.sqrt (q:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    rw [Real.sqrt_eq_rpow] at hl
    have hh := Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)/2 ≤ 1-1/4)
    linarith
  · refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_natCast_cpow_of_pos (by omega), sub_re, one_re, hs, norm_one]
    have hh := Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)-9/4 ≤ -1)
    rw [Real.rpow_neg_one] at hh
    have hi : (q:ℝ)⁻¹ ≤ (2:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h₂
    linarith

theorem dilationFactor_horizontal {q : ℕ} (hq : 1 < q) {s : ℂ}
    (hs : Real.cos (Real.log q * s.im) ≤ 0) :
    1 ≤ ‖dilationFactor q s‖ := by
  have hn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dilationFactor_eq_sub_pow hq]
  refine le_trans ?_ (re_le_norm _)
  rw [sub_re, one_re, cpow_def_of_ne_zero hn, exp_re, ← ofReal_natCast,
    ← ofReal_log (Nat.cast_nonneg _)]
  simp only [mul_im, ofReal_re, sub_im, one_im, zero_sub, mul_neg, ofReal_im,
    zero_mul, add_zero, Real.cos_neg]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hs))

theorem exists_dilation_height {q : ℕ} (hq : 1 < q) (R : ℝ) :
    ∃ Y ∈ Set.Icc R (R + Real.pi / Real.log q), Real.cos (Real.log q * Y) ≤ 0 := by
  have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hp : R ≤ R + Real.pi / Real.log q := le_add_of_nonneg_right (by positivity)
  by_cases h : Real.cos (Real.log q * R) ≤ 0
  · exact ⟨R, ⟨le_rfl,hp⟩, h⟩
  refine ⟨_, ⟨hp,le_rfl⟩, ?_⟩
  rw [mul_add, mul_div_cancel₀ _ hl.ne', Real.cos_add_pi]
  exact neg_nonpos.mpr (le_of_not_ge h)

end FormalDerivativeRiemann.Dedekind
