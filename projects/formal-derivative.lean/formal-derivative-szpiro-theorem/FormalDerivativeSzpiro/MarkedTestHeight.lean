import FormalDerivativeSzpiro.MarkedRowUpper
import FormalDerivativeSzpiro.MarkedRowJet

/-! Bound the cost of a Hasse test. The order lowers the exponent
of the node, and the binomial coefficient costs nothing at finite places. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K] {d k : ℕ}

theorem row_test_entry (z : K) (k : ℕ) (j : Fin (d+1)) :
    rowTest d k z j = (j.val.choose k : K) * z^(j.val-k) := by
  rw [rowTest,X_pow_eq_monomial,hasseDeriv_monomial,eval_monomial,mul_one]

variable [NumberField K]

theorem row_test_height (z : K) (hk : k ≤ d) :
    logHeight (rowTest d k z) ≤ ((d-k : ℕ) : ℝ) * logHeight₁ z +
      (totalWeight K : ℝ) * Real.log (d.choose k : ℝ) := by
  have hA : rowTest d k z ≠ 0 := by
    intro h
    have h' := congrFun h ⟨k,by omega⟩
    rw [row_test_entry] at h'
    simp at h'
  have hz : finiteTerms (fun v : AbsoluteValue K ℝ => Real.posLog (v (z^(d-k)))) := by
    by_cases h : z^(d-k) = 0
    · simp [finiteTerms,h,Real.posLog,Function.HasFiniteSupport,Function.support]
    · exact positive_terms h
  have hb (v : AbsoluteValue K ℝ) (j : Fin (d+1)) :
      v (z^(j.val-k)) ≤ Real.exp (Real.posLog (v (z^(d-k)))) :=
    row_power_bound (d := d-k) v z ⟨j.val-k,by omega⟩
  rw [← logHeight₁_pow,← sum_positive]
  apply row_peak_upper hA hz
  · intro v j
    rw [row_test_entry,map_mul,v.map_natCast,Real.exp_add,
      Real.exp_log (by exact_mod_cast Nat.choose_pos hk : (0:ℝ) < d.choose k),mul_comm]
    exact mul_le_mul (hb v.val j) (by exact_mod_cast Nat.choose_le_choose k (Nat.le_of_lt_succ j.isLt))
      (Nat.cast_nonneg _) (Real.exp_pos _).le
  · intro P j
    rw [row_test_entry,map_mul]
    have hn (n : ℕ) : FinitePlace.mk P (n : K) ≤ 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ]
        exact ((FinitePlace.mk P).add_le _ _).trans (max_le ih (map_one _).le)
    exact (mul_le_of_le_one_left ((FinitePlace.mk P).val.nonneg _) (hn _)).trans
      (hb (FinitePlace.mk P).val j)

end FormalDerivative.Szpiro.FieldProfile.Line
