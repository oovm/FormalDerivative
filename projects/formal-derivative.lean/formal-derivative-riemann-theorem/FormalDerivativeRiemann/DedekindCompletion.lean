import FormalDerivativeRiemann.DedekindContinuation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# 数域 Dedekind ζ 的无穷位因子

在正实部半平面，判别式和两类 Gamma 因子都不丢失读数。
延拓在 1 处的占位值不参与零点比较。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace Complex
set_option autoImplicit false

variable (K : Type*) [Field K] [NumberField K]

noncomputable def completionFactor (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

noncomputable def completedZeta (s : ℂ) : ℂ :=
  completionFactor K s * continuedZeta K s

private theorem abs_discr_cast_ne : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private theorem gammaComplex_ne {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr
    (.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
    (Complex.Gamma_ne_zero_of_re_pos hs)

theorem completionFactor_ne_zero {s : ℂ} (hs : 0 < s.re) : completionFactor K s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (abs_discr_cast_ne K)))
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))) (pow_ne_zero _ (gammaComplex_ne hs))

theorem completionFactor_differentiable {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (completionFactor K) s := by
  have hr : DifferentiableAt ℂ Gammaℝ s := by
    have h := (differentiable_Gammaℝ_inv s).inv
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
    change DifferentiableAt ℂ ((Gammaℝ : ℂ → ℂ)⁻¹)⁻¹ s at h
    rwa [inv_inv] at h
  have hc : DifferentiableAt ℂ Gammaℂ s := by
    have h := (differentiable_Gammaℂ_inv s).inv
      (inv_ne_zero (gammaComplex_ne hs))
    change DifferentiableAt ℂ ((Gammaℂ : ℂ → ℂ)⁻¹)⁻¹ s at h
    rwa [inv_inv] at h
  exact (((differentiableAt_id.div_const (2 : ℂ)).const_cpow
    (.inl (abs_discr_cast_ne K))).mul (hr.pow _)).mul (hc.pow _)

theorem completedZeta_differentiable {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    DifferentiableAt ℂ (completedZeta K) s :=
  (completionFactor_differentiable K hs).mul (continuedZeta_differentiable K hs hne)

theorem completedZeta_zero_iff {s : ℂ} (hs : 0 < s.re) (_hne : s ≠ 1) :
    completedZeta K s = 0 ↔ continuedZeta K s = 0 := by
  rw [completedZeta, mul_eq_zero, or_iff_right (completionFactor_ne_zero K hs)]

theorem completedZeta_zero_iff_readout (W : LogWeight K) {m : ℕ} (hm : 1 < m)
    {s : ℂ} (hs : 0 < s.re) (hlt : s.re < 1) :
    completedZeta K s = 0 ↔ smoothReadout W m (Module.finrank ℚ K) s = 0 :=
  (completedZeta_zero_iff K hs (fun he => hlt.ne (by rw [he, one_re]))).trans
    (continuedZeta_zero_iff_readout K W hm hs hlt)

end FormalDerivativeRiemann.Dedekind
