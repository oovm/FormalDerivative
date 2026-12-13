import FormalDerivativeRiemann.DedekindThetaConstant
import FormalDerivativeRiemann.DedekindConeSeries

/-! Unfold the explicit theta kernel without discarding multiplicities or torsion. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.Units NumberField.mixedEmbedding.fundamentalCone
open Ideal Finset
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable (K : Type*) [Field K] [NumberField K]

theorem idealTheta_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun J : (Ideal (𝓞 K))⁰ => archProfile K (absNorm J.val * t)) (idealTheta K t) := by
  let F := fun J : Ideal (𝓞 K) =>
    if absNorm J = 0 then (0 : ℂ) else archProfile K (absNorm J * t)
  obtain ⟨C,_,hC⟩ := archProfile_power_bound K 1
  have hs : Summable F := by
    have hz := idealTerm_summable K (s := ((2 : ℕ) : ℂ)) (by norm_num)
    refine (hz.norm.mul_right (C / t^2)).of_norm_bounded ?_
    intro J
    by_cases h : absNorm J = 0
    · rw [show F J = 0 from ite_eq_left h, norm_zero]
      simp only [idealTerm, h, LSeries.term_zero, norm_zero, zero_mul, le_refl]
    have hp : 0 < (absNorm J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [show F J = _ from ite_eq_right h, idealTerm, LSeries.norm_term_eq, ite_eq_right h,
      Complex.natCast_re, Real.rpow_natCast, norm_one]
    refine ((le_div_iff₀ (pow_pos (mul_pos hp ht) 2)).mpr (hC _ (mul_pos hp ht))).trans_eq ?_
    rw [mul_pow]; ring
  have he : (∑' J, F J) = idealTheta K t := by
    rw [← (hs.hasSum.tsum_fiberwise (absNorm : Ideal (𝓞 K) → ℕ)).tsum_eq]
    unfold idealTheta idealDilation
    refine tsum_congr fun n => ?_
    change (∑' J : {J : Ideal (𝓞 K) // absNorm J = n}, F J.val) = _
    simp only [F, show ∀ J : {J : Ideal (𝓞 K) // absNorm J = n},
      absNorm J.val = n from fun J => J.property, tsum_const, nsmul_eq_mul]
    by_cases hn : n = 0
    · simp [hn]
    rw [ite_eq_right hn, normCount_apply K hn]
  have he' : Function.support F ⊆ Set.range (fun J : (Ideal (𝓞 K))⁰ => J.val) := by
    intro J hJ
    have hn : J ≠ 0 := by rintro rfl; exact hJ (by simp [F])
    exact ⟨⟨J,mem_nonZeroDivisors_of_ne_zero hn⟩,rfl⟩
  rw [← he, ← (show Function.Injective (fun J : (Ideal (𝓞 K))⁰ => J.val) from
    Subtype.val_injective).tsum_eq he']
  refine (hs.subtype (fun J => J ∈ (Ideal (𝓞 K))⁰)).hasSum.congr_fun fun J => ?_
  exact (ite_eq_right (absNorm_ne_zero_of_nonZeroDivisors J)).symm

noncomputable def classTheta (C : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  ∑' J : ClassIdeals K C, archProfile K (absNorm J.val.val * t)

theorem sum_classTheta {t : ℝ} (ht : 0 < t) :
    ∑ C : ClassGroup (𝓞 K), classTheta K C t = idealTheta K t := by
  have h : HasSum (fun C => classTheta K C t) (idealTheta K t) :=
    (idealTheta_hasSum K ht).tsum_fiberwise (ClassGroup.mk0 (R := 𝓞 K))
  rw [← h.tsum_eq, tsum_fintype]

theorem classTheta_cone {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = C⁻¹) {t : ℝ} (ht : 0 < t) :
    HasSum (fun a : idealSet K J => archProfile K (coneHeight K J a * t))
      ((torsionOrder K : ℂ) * classTheta K C t) := by
  apply cone_weight_hasSum hJ (fun x => archProfile K (x*t))
  exact ((idealTheta_hasSum K ht).summable.subtype (fun I => ClassGroup.mk0 I = C)).hasSum

end FormalDerivativeRiemann.Dedekind
