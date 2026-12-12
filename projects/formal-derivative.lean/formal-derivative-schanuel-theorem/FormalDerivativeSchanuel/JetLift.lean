import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# From a section of the Taylor map to a witness at a specified point

The last lift is zero modulo X^N. The first lift has nonzero observation.
The adjacent differences cannot all vanish at any nonzero argument.
-/

noncomputable section

namespace FormalDerivativeSchanuel.JetLift

open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι]

def row (R : ℕ → ι → K[X]) (k : ℕ) (i : ι) : K[X] :=
  X * R k i - R (k + 1) i

/-- All differences have the same order of contact, even when the
lifts represent the monomials only modulo X^N. -/
theorem contact {R : ℕ → ι → K[X]} {g : ι → K[X]} {N k : ℕ}
    (h : ∀ j ≤ N, X ^ N ∣ (∑ i, R j i * g i) - X ^ j) (hk : k < N) :
    X ^ N ∣ ∑ i, row R k i * g i := by
  have he : ∑ i, row R k i * g i =
      X * ((∑ i, R k i * g i) - X ^ k) - ((∑ i, R (k+1) i * g i) - X ^ (k+1)) := by
    simp only [row, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [pow_succ]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right (h k hk.le) _) (h (k + 1) hk)

/-- No assumption on the weights at the specified point, other than
the initial observation. They need not agree with the Taylor data. -/
theorem exists_nonzero {R : ℕ → ι → K[X]} {g : ι → K[X]} {N : ℕ}
    (h : ∀ j ≤ N, X ^ N ∣ (∑ i, R j i * g i) - X ^ j)
    (hend : ∀ i, R N i = 0) {a : K} (ha : a ≠ 0) (w : ι → K)
    (hstart : ∑ i, (R 0 i).eval a * w i ≠ 0) :
    ∃ k < N, (X ^ N ∣ ∑ i, row R k i * g i) ∧
      ∑ i, (row R k i).eval a * w i ≠ 0 := by
  by_contra! hbad
  have hn (k : ℕ) (hk : k ≤ N) : ∑ i, (R k i).eval a * w i ≠ 0 := by
    induction k with
    | zero => exact hstart
    | succ k ih =>
      have hz := hbad k hk (contact h hk)
      simp only [row, eval_sub, eval_mul, eval_X, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum] at hz
      rw [← sub_eq_zero.mp hz]
      exact mul_ne_zero ha (ih (Nat.le_of_succ_le hk))
  exact hn N le_rfl (by simp [hend])

omit [Fintype ι] in
/-- Only one more degree is needed for the difference. -/
theorem degree_le {R : ℕ → ι → K[X]} {k d : ℕ} {i : ι}
    (h : (R k i).natDegree ≤ d) (h' : (R (k+1) i).natDegree ≤ d) :
    (row R k i).natDegree ≤ d + 1 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le _ (by omega)
  exact (natDegree_mul_le.trans (by rw [natDegree_X]; omega))

end FormalDerivativeSchanuel.JetLift
