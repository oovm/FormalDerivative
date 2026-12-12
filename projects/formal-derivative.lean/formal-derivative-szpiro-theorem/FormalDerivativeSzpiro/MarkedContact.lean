import FormalDerivativeSzpiro.MarkedReduction

/-! Taylor coefficients of the same finite marked configuration before
and after reduction. No factorials, division or characteristic bounds. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Finset
open scoped Classical

variable {ι A R : Type*} [CommRing A] [CommRing R]

private theorem units_of_factors (s : Finset ι) (f : ι → A) :
    IsUnit (∏ j ∈ s, f j) ↔ ∀ j ∈ s, IsUnit (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, IsUnit.mul_iff, ih, forall_mem_insert]

variable [Fintype ι]

/-- Include the two marks by taking y to be a lift of nodes z. -/
noncomputable def contactPoly (y : ι → A) (m : ι → ℕ) : A[X] :=
  ∏ i, (X - C (y i)) ^ m i

theorem contact_coeff (y : ι → A) (m : ι → ℕ) (i : ι) (k : ℕ) (hk : k ≤ m i) :
    eval (y i) (hasseDeriv k (contactPoly y m)) =
      if k = m i then ∏ j ∈ univ.erase i, (y i - y j) ^ m j else 0 := by
  rw [← taylor_coeff, contactPoly, ← prod_erase_mul _ _ (mem_univ i),
    taylor_mul, taylor_pow, taylor_X_sub_C, coeff_mul_X_pow']
  rcases hk.eq_or_lt with h | h
  · subst k
    simp only [le_refl, ↓reduceIte, tsub_self, taylor_coeff_zero, eval_prod,
      eval_pow, eval_sub, eval_X, eval_C]
  · simp only [not_le.mpr h, h.ne, ↓reduceIte]

/-- A first derivative reads exactly whether any difference at this
node is a nonunit, even over a ring with zero divisors. -/
theorem contact_derivative_iff (y : ι → A) (i : ι) :
    IsUnit (eval (y i) (derivative (contactPoly y (fun _ => 1)))) ↔
      ∀ j, i ≠ j → IsUnit (y i - y j) := by
  rw [← hasseDeriv_one, contact_coeff y (fun _ => 1) i 1 le_rfl, ite_eq_left rfl, units_of_factors]
  simp only [mem_erase, mem_univ, and_true, pow_one, ne_comm]

/-- Reduce the polynomial defined upstairs. The first nonzero Taylor
coefficient at each image is a unit, including when the characteristic
divides the prescribed multiplicity. -/
theorem reduced_contact {y : ι → A} (hy : ∀ i j, i ≠ j → IsUnit (y i - y j))
    (f : A →+* R) (m : ι → ℕ) (i : ι) :
    (∀ k < m i, eval (f (y i)) (hasseDeriv k ((contactPoly y m).map f)) = 0) ∧
      IsUnit (eval (f (y i)) (hasseDeriv (m i) ((contactPoly y m).map f))) := by
  constructor
  · intro k hk
    rw [hasseDeriv_map, eval_map_apply, contact_coeff y m i k hk.le, ite_eq_right hk.ne, map_zero]
  · rw [hasseDeriv_map, eval_map_apply, contact_coeff y m i (m i) le_rfl, ite_eq_left rfl]
    apply IsUnit.map
    rw [units_of_factors]
    intro j hj
    exact (hy i j (mem_erase.mp hj).1.symm).pow _

end FormalDerivative.Szpiro.FieldProfile.Line
