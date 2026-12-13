import FormalDerivativeSzpiro.MarkedRowTarget

/-! One projective coefficient array pays at every node where the
common output survives. This does not assume survival away from the target. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I J A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I]

theorem row_batch_price {d m : ℕ} (hm : 0 < m) (z : J → 𝓞 K)
    (u : J → A → I → 𝓞 K) (a₀ : A) (t : J)
    (f : J → AbsoluteValue K ℝ → ℝ) (hf : ∀ j, finiteTerms (f j))
    (hu : ∀ j v, ∃ a, ∀ i, v (u j a i : K) ≤ Real.exp (f j v))
    (h : centerRow (algebraMap (𝓞 K) K) d m (fun ja : J × A => z ja.1)
      (fun ja i => u ja.1 ja.2 i - u ja.1 a₀ i) (z t) (u t a₀)) :
    ∃ P : I → K[X], (∀ i, (P i).natDegree ≤ d) ∧
      (∀ j a, (X-C (z j : K))^m ∣ ∑ i, ((u j a i : K) - (u j a₀ i : K)) • P i) ∧
      (∑ i, (u t a₀ i : K) * eval (z t : K) (P i)) = 1 ∧
      ∀ j, (∑ i, (u j a₀ i : K) * eval (z j : K) (P i)) ≠ 0 →
        -placeSum (f j) ≤ logHeight (rowCoeffs d P) + d * logHeight₁ (z j : K) +
          (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1)) := by
  obtain ⟨P,hP,hj,ht⟩ := h
  have hd (j : J) (a : A) :
      (X-C (z j : K))^m ∣ ∑ i, ((u j a i : K) - (u j a₀ i : K)) • P i := by
    have hh := hj (j,a)
    simp only [map_sub] at hh
    exact hh
  refine ⟨P,hP,hd,ht,?_⟩
  intro j hw
  apply row_output_price hP (z j : K) (fun a i => (u j a i : K)) hw _ (hf j) (hu j)
  intro a
  have hh := dvd_iff_isRoot.mp ((dvd_pow_self (X-C (z j : K)) hm.ne').trans (hd j a))
  simp only [IsRoot,eval_finsetSum,eval_smul,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
    sub_eq_zero] at hh
  exact hh

end FormalDerivative.Szpiro.FieldProfile.Line
