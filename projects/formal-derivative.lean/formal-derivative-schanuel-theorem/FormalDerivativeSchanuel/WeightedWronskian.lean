import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# Weighted polynomial derivatives and the Wronskian degree

Removing the exponential factor from the derivative of P exp(λX)
leaves P' + λP. Distinct weights force a nonzero top determinant.
-/

noncomputable section

namespace FormalDerivativeSchanuel.WeightedWronskian

open Polynomial Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- Polynomial parts of the column derivatives. -/
def step (w : Fin m → K) (p : Fin m → K[X]) (j : Fin m) : K[X] :=
  derivative (p j) + C (w j) * p j

def wr (w : Fin m → K) (p : Fin m → K[X]) : Matrix (Fin m) (Fin m) K[X] :=
  Matrix.of fun i j => ((step w)^[i.val] p) j

private theorem iter_degree (w : Fin m → K) (p : Fin m → K[X]) (j : Fin m) (k : ℕ) :
    (((step w)^[k] p) j).natDegree ≤ (p j).natDegree := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', step]
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih))
      ((natDegree_C_mul_le _ _).trans ih)

private theorem iter_coeff (w : Fin m → K) (p : Fin m → K[X]) (j : Fin m) (k : ℕ) :
    (((step w)^[k] p) j).coeff (p j).natDegree = w j ^ k * (p j).leadingCoeff := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', step, coeff_add, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (iter_degree w p j k)),
      zero_mul, zero_add, coeff_C_mul, ih, pow_succ]
    ring

private theorem product_coeff {ι : Type*} (s : Finset ι) (f : ι → K[X]) (d : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a)
        ((natDegree_prod_le s f).trans (Finset.sum_le_sum fun i _ => h i)), ih]

/-- The coefficient of the sum of the column degrees is a scaled Vandermonde. -/
theorem top_coefficient (w : Fin m → K) (p : Fin m → K[X]) :
    (wr w p).det.coeff (∑ j, (p j).natDegree) =
      (vandermonde w).det * ∏ j, (p j).leadingCoeff := by
  let A := (vandermonde w)ᵀ * diagonal (fun j => (p j).leadingCoeff)
  have he : A.det = (vandermonde w).det * ∏ j, (p j).leadingCoeff := by
    unfold A
    rw [det_mul, det_transpose, det_diagonal]
  rw [← he, det_apply, det_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hc : (∏ i, wr w p (σ i) i).coeff (∑ j, (p j).natDegree) =
      ∏ i, A (σ i) i := by
    rw [product_coeff Finset.univ (fun i => wr w p (σ i) i) (fun i => (p i).natDegree)
      (fun i => iter_degree w p i (σ i).val)]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold A
    rw [mul_diagonal, transpose_apply, vandermonde_apply]
    exact iter_coeff w p i (σ i).val
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul, hc]
  · rw [hs, Units.neg_smul, Units.neg_smul, one_smul, one_smul, coeff_neg, hc]

theorem det_ne_zero {w : Fin m → K} {p : Fin m → K[X]}
    (hw : Function.Injective w) (hp : ∀ j, p j ≠ 0) : (wr w p).det ≠ 0 := by
  intro h
  have hc := top_coefficient w p
  rw [h, coeff_zero] at hc
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hw)
    (Finset.prod_ne_zero_iff.mpr fun j _ => leadingCoeff_ne_zero.mpr (hp j)) hc.symm

theorem degree_le (w : Fin m → K) (p : Fin m → K[X]) :
    (wr w p).det.natDegree ≤ ∑ j, (p j).natDegree := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact Finset.sum_le_sum fun j _ => iter_degree w p j (σ j).val

end FormalDerivativeSchanuel.WeightedWronskian
