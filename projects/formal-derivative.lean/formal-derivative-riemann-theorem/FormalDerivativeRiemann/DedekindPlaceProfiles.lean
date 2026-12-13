import FormalDerivativeRiemann.DedekindCompletion
import FormalDerivativeElementary.MellinProduct

/-! Archimedean profiles in the positive multiplicative norm variable. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex MeasureTheory FormalDerivativeElementary
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 750000

noncomputable def normExponential (u t : ℝ) : ℂ := Real.exp (-(u*t))

noncomputable def realPlaceProfile (t : ℝ) : ℂ := 2 * normExponential π (t ^ (2 : ℝ))

noncomputable def complexPlaceProfile (t : ℝ) : ℂ := 2 * normExponential (2*π) t

theorem measurable_realPlaceProfile : Measurable realPlaceProfile := by
  unfold realPlaceProfile normExponential
  fun_prop

theorem measurable_complexPlaceProfile : Measurable complexPlaceProfile := by
  unfold complexPlaceProfile normExponential
  fun_prop

theorem normExponential_mellin {s : ℂ} (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    HasMellin (normExponential u) s ((u : ℂ) ^ (-s) * Gamma s) := by
  let f := fun t : ℝ => (Real.exp (-t) : ℂ)
  have h : HasMellin f s (Gamma s) := by
    constructor
    · simpa only [MellinConvergent, f, smul_eq_mul, mul_comm] using
        Complex.GammaIntegral_convergent hs
    · rw [Complex.Gamma_eq_integral hs]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_comm _ _
  exact ⟨(MellinConvergent.comp_mul_left hu).mpr h.1,
    (mellin_comp_mul_left f s hu).trans (congrArg ((u : ℂ) ^ (-s) * ·) h.2)⟩

theorem realPlaceProfile_mellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin realPlaceProfile s (Gammaℝ s) := by
  have hr : 0 < (s / (2 : ℝ)).re := by push_cast; rw [div_ofNat_re]; positivity
  have h := normExponential_mellin hr Real.pi_pos
  have hc := (MellinConvergent.comp_rpow (by norm_num : (2 : ℝ) ≠ 0)).mpr h.1
  refine ⟨hc.const_smul (2 : ℂ), ?_⟩
  change mellin (fun t : ℝ => (2 : ℂ) • normExponential π (t ^ (2 : ℝ))) s = _
  rw [mellin_const_smul (fun t : ℝ => normExponential π (t ^ (2 : ℝ))),
    mellin_comp_rpow, h.2, ← Complex.coe_smul, Gammaℝ_def, smul_eq_mul, smul_eq_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), ofReal_inv, ofReal_ofNat, neg_div]
  ring

theorem complexPlaceProfile_mellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin complexPlaceProfile s (Gammaℂ s) := by
  have h := normExponential_mellin hs (show 0 < 2 * π by positivity)
  refine ⟨h.1.const_smul (2 : ℂ), ?_⟩
  change mellin (fun t : ℝ => (2 : ℂ) • normExponential (2*π) t) s = _
  rw [mellin_const_smul (normExponential (2*π)), h.2, Gammaℂ_def,
    smul_eq_mul, ofReal_mul, ofReal_ofNat, mul_assoc]

end FormalDerivativeRiemann.Dedekind
