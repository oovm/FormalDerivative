import FormalDerivativeRiemann.DedekindCompensationObstruction
import FormalDerivativeRiemann.DedekindBandCeiling

/-!
# 从给定高度和矩形上界得到可用于对数矩的圆盘
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex

variable (K : Type*) [Field K] [NumberField K]

noncomputable def boxWidth (T : ℝ) : ℝ :=
  residueBandWidth K (heightBox_bounds K (2*T)).choose

theorem boxWidth_pos (T : ℝ) : 0 < boxWidth K T :=
  residueBandWidth_pos K (zero_lt_one.trans_le (heightBox_bounds K (2*T)).choose_spec.1)

theorem boxWidth_le_half (T : ℝ) : boxWidth K T ≤ 1/2 := min_le_left _ _

theorem boxWidth_regular {T : ℝ} {s : ℂ} (hr : 1 - boxWidth K T ≤ s.re)
    (hi : |s.im| ≤ T) : regularZeta K s ≠ 0 := by
  by_cases he : s = 1
  · rw [he]
    exact regularZeta_nonzero K (by simp)
  have hh := (heightBox_bounds K (2*T)).choose_spec
  rw [(regularZeta_near K he).eq_of_nhds]
  exact mul_ne_zero (sub_ne_zero.mpr he)
    (continuedZeta_band_of_bound K (zero_lt_one.trans_le hh.1) hh.2 hr hi he)

theorem regular_disk_of_boxWidth {T c d : ℝ} (ht : 0 ≤ T) (hc : 1 < c)
    (hd : 0 < d) (hw : d ≤ boxWidth K T) (hT : 2*c*d ≤ T^2) :
    ∀ s : ℂ, ‖(c:ℂ)-s‖ ≤ c-1+d → regularZeta K s ≠ 0 := by
  intro s hs
  rcases le_total 1 s.re with h | h
  · exact regularZeta_nonzero K h
  have hx := (Complex.re_le_norm ((c:ℂ)-s)).trans hs
  rw [sub_re,ofReal_re] at hx
  apply boxWidth_regular K (T := T) (by linarith)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sub_re,ofReal_re,
    sub_im,ofReal_im,zero_sub,neg_mul_neg] at hh
  have hb : (c-1)^2 ≤ (c-s.re)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hd' := hw.trans (boxWidth_le_half K T)
  have hi : |s.im|^2 ≤ T^2 := by rw [sq_abs]; nlinarith
  exact le_of_sq_le_sq hi ht

end FormalDerivativeRiemann.Dedekind
