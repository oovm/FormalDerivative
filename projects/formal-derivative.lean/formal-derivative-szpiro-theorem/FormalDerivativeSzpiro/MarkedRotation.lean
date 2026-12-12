import FormalDerivativeSzpiro.MarkedExceptional

/-! Changing the reference coordinate on a marked triple does not
change its projective height or its truncated support. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

def rotate (t : K) : K := -(t+1)/t

theorem rotate_regular {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    rotate t ≠ 0 ∧ rotate t + 1 ≠ 0 := by
  have he : rotate t + 1 = -t⁻¹ := by
    unfold rotate
    field_simp
    ring
  exact ⟨div_ne_zero (neg_ne_zero.mpr hs) ht,he.symm ▸ neg_ne_zero.mpr (inv_ne_zero ht)⟩

def cycle : Fin 3 ≃ Fin 3 where
  toFun i := i+1
  invFun i := i+2
  left_inv := by decide
  right_inv := by decide

theorem affine_rotate {t : K} (ht : t ≠ 0) :
    affine (rotate t) = t⁻¹ • (affine t ∘ cycle) := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change -(t+1)/t = t⁻¹ * -(t+1)
    field_simp
  · change -(-(t+1)/t + 1) = t⁻¹ * 1
    field_simp
    ring
  · change 1 = t⁻¹ * t
    exact (inv_mul_cancel₀ ht).symm

variable [NumberField K]

theorem rotate_height {t : K} (ht : t ≠ 0) :
    logHeight (affine (rotate t)) = logHeight (affine t) := by
  rw [affine_rotate ht,logHeight_smul_eq_logHeight _ (inv_ne_zero ht),logHeight_comp_equiv]

theorem rotate_truncated {t : K} (ht : t ≠ 0) :
    truncated (affine (rotate t)) = truncated (affine t) := by
  rw [affine_rotate ht,truncated_scale (inv_ne_zero ht)]
  unfold truncated
  refine finsum_congr fun P => ?_
  have he : (∀ i j, P.valuation K ((affine t ∘ cycle) i) =
      P.valuation K ((affine t ∘ cycle) j)) ↔
      ∀ i j, P.valuation K (affine t i) = P.valuation K (affine t j) := by
    constructor
    · intro h i j
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (cycle.symm i) (cycle.symm j)
    · exact fun h i j => h (cycle i) (cycle j)
  simp only [he]

theorem rotate_pair_height {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    logHeight (affine t) - archError K ≤ logHeight₁ (rotate t) ∧
      logHeight₁ (rotate t) ≤ logHeight (affine t) := by
  obtain ⟨hu,hv⟩ := rotate_regular ht hs
  rw [← rotate_height ht]
  refine ⟨sub_le_iff_le_add.mpr (affine_height hu),?_⟩
  rw [scale_jac hu hv,logHeight_smul_eq_logHeight _ (mul_ne_zero hu hv)]
  exact parameter_le hu hv

end FormalDerivative.Szpiro.FieldProfile.Line
