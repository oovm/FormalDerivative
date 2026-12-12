import FormalDerivativeSzpiro.MarkedSpecialize

/-! The one-variable joint radical is exactly the finite cost of the
three logarithmic charts at the same parameter. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

def affine (t : K) : Fin 3 → K := ![t,-(t+1),1]

theorem scale_jac {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    affine t = (t*(t+1)) • jac t := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change t = t*(t+1)*(1/(t+1))
    field_simp
  · change -(t+1) = t*(t+1)* -(1/t)
    field_simp
  · change 1 = t*(t+1)*(1/(t*(t+1)))
    field_simp

variable [NumberField K]

noncomputable def joint (z : K) : ℝ :=
  ∑ᶠ P : Place K, if P.valuation K z = 1 ∧ P.valuation K (1-z) = 1 then 0 else weight P

theorem affine_units (P : Place K) (t : K) :
    (∀ i j, P.valuation K (affine t i) = P.valuation K (affine t j)) ↔
      P.valuation K (-t) = 1 ∧ P.valuation K (1- -t) = 1 := by
  rw [Valuation.map_neg,sub_neg_eq_add,add_comm (1:K) t]
  constructor
  · intro h
    have h0 : P.valuation K t = P.valuation K 1 := h 0 2
    have h1 : P.valuation K (-(t+1)) = P.valuation K 1 := h 1 2
    rw [map_one] at h0
    rw [Valuation.map_neg,map_one] at h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩
    have hu (i : Fin 3) : P.valuation K (affine t i) = 1 := by
      fin_cases i
      · exact h0
      · exact (Valuation.map_neg _ _).trans h1
      · exact map_one (P.valuation K)
    exact fun i j => (hu i).trans (hu j).symm

theorem joint_eq {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    joint (-t) = truncated (jac t) := by
  rw [← truncated_scale (mul_ne_zero ht hs),← scale_jac ht hs]
  unfold joint truncated
  exact finsum_congr fun P => by simp only [affine_units]

theorem score_joint {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    IsGreatest {z : ℝ | ∃ r s, score t r s = z}
      (logHeight (affine t) - joint (-t)) := by
  rw [joint_eq ht hs,scale_jac ht hs,logHeight_smul_eq_logHeight _ (mul_ne_zero ht hs)]
  exact score_max ht hs

end FormalDerivative.Szpiro.FieldProfile.Line
