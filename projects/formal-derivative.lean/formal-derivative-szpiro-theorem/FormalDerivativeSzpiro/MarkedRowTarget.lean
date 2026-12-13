import FormalDerivativeSzpiro.MarkedRowCost
import FormalDerivativeSzpiro.MarkedCenterRow

/-! On the soluble side of the centered row problem the same
polynomials are tested against every alternative of the target. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]
variable {d m : ℕ}

theorem row_target_price {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ d)
    (hm : 0 < m) (z : K) (u : A → I → K) (a₀ : A)
    (hd : ∀ a, (X-C z)^m ∣ ∑ i, (u a i - u a₀ i) • P i)
    (ht : ∑ i, u a₀ i * eval z (P i) = 1)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (hu : ∀ v, ∃ a, ∀ i, v (u a i) ≤ Real.exp (f v)) :
    -placeSum f ≤ logHeight (rowCoeffs d P) + d * logHeight₁ z +
      (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1)) := by
  apply row_output_price hP z u one_ne_zero _ hf hu
  intro a
  have h := dvd_iff_isRoot.mp ((dvd_pow_self (X-C z) hm.ne').trans (hd a))
  simp only [IsRoot,eval_finsetSum,eval_smul,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
    sub_eq_zero] at h
  exact h.trans ht

end FormalDerivative.Szpiro.FieldProfile.Line
