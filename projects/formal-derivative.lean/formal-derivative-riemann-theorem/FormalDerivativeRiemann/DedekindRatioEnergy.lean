import FormalDerivativeRiemann.DedekindRatioMatch

/-!
# 选定若干比例之后，横向和纵向的重数共同控制全部交叉项
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def ratioContribution (S : Finset (ℕ × ℕ)) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ range N, ∑ n ∈ range N, if n ≠ m ∧ matchedRatio S m n then
    (heatTerm K m t * conj (heatTerm K n t)).re else 0

private theorem ratio_axis (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m)
    (P : ℕ → ℕ → Prop) [∀ m n, Decidable (P m n)] (B : ℕ)
    (hc : ∀ m, #((range N).filter (P m)) ≤ B) :
    (∑ m ∈ range N, ∑ n ∈ range N, if P m n then f m else 0) ≤
      B * ∑ m ∈ range N, f m := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc m)) (hf m)

theorem ratioContribution_le (S : Finset (ℕ × ℕ)) (t : ℝ) (N : ℕ) :
    |ratioContribution K S t N| ≤ (#S : ℝ) * ∑ n ∈ range N, ‖heatTerm K n t‖ ^ 2 := by
  let f (n : ℕ) := ‖heatTerm K n t‖ ^ 2
  let P (m n : ℕ) := n ≠ m ∧ matchedRatio S m n
  have hr := ratio_axis N f (fun _ => sq_nonneg _) P #S (ratio_row_card S N)
  have hc := ratio_axis N f (fun _ => sq_nonneg _) (fun n m => P m n) #S (ratio_col_card S N)
  rw [sum_comm] at hc
  have hpair (m n : ℕ) : |(heatTerm K m t * conj (heatTerm K n t)).re| ≤
      (f m + f n) / 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    unfold f
    nlinarith [sq_nonneg (‖heatTerm K m t‖ - ‖heatTerm K n t‖)]
  have h := add_le_add hr hc
  rw [← sum_add_distrib] at h
  have h' : |ratioContribution K S t N| ≤
      (∑ m ∈ range N, ((∑ n ∈ range N, if P m n then f m else 0) +
        ∑ n ∈ range N, if P m n then f n else 0)) / 2 := by
    unfold ratioContribution
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
    rw [← sum_add_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    change |if P m n then (heatTerm K m t * conj (heatTerm K n t)).re else (0:ℝ)| ≤ _
    by_cases hp : P m n
    · simpa only [ite_eq_left hp] using hpair m n
    · simp [hp]
  exact h'.trans ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_of_eq (by unfold f; ring)))

end FormalDerivativeRiemann.Dedekind
