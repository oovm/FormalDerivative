module

public import FormalDerivativeElementary.ExponentialCellBound
import Mathlib.Tactic

public section

/-! A single lift controls the combined exponential loss for every finite test family. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- Minimize the total risk, including the inherited weights of all tests.
The missing mass can be assigned to the minimizer because scores are nonnegative. -/
theorem choose_exp_cell {α ι : Type*} (A : Finset α) (S : Finset ι)
    (p : α → ℝ) (X : ι → α → ℝ) (r : ι → ℝ) {t D : ℝ}
    (hA : A.Nonempty) (ht : 0 ≤ t) (hp : ∀ a ∈ A, 0 ≤ p a)
    (hm : ∑ a ∈ A, p a ≤ 1) (hr : ∀ j ∈ S, 0 ≤ r j)
    (hx : ∀ j ∈ S, ∀ a ∈ A, X j a ∈ Set.Icc (0:ℝ) D) :
    ∃ a ∈ A, ∑ j ∈ S, r j * Real.exp (-(t*X j a)) ≤
      ∑ j ∈ S, r j * Real.exp (-(t*(1-t*D) * ∑ b ∈ A, p b * X j b)) := by
  let F := fun a => ∑ j ∈ S, r j * Real.exp (-(t*X j a))
  obtain ⟨a,ha,hmin⟩ := exists_min_image A F hA
  have hcap : F a ≤ ∑ j ∈ S, r j := by
    refine sum_le_sum fun j hj => mul_le_of_le_one_right (hr j hj) ?_
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hx j hj a ha).1))
  refine ⟨a,ha,?_⟩
  calc
    F a = (1 - ∑ b ∈ A, p b) * F a + ∑ b ∈ A, p b * F a := by
      rw [← sum_mul]; ring
    _ ≤ (1 - ∑ b ∈ A, p b) * (∑ j ∈ S, r j) + ∑ b ∈ A, p b * F b :=
      add_le_add (mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hm))
        (sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hmin b hb) (hp b hb))
    _ = ∑ j ∈ S, r j * ((1 - ∑ b ∈ A, p b) +
        ∑ b ∈ A, p b * Real.exp (-(t*X j b))) := by
      unfold F
      simp only [mul_add,mul_sum]
      rw [sum_comm (s := A) (t := S),← sum_add_distrib]
      refine sum_congr rfl fun j _ => congrArg₂ (· + ·) (mul_comm _ _) ?_
      exact sum_congr rfl fun b _ => mul_left_comm _ _ _
    _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (exp_neg_cell_mean A p (X j) ht hp (hx j hj)) (hr j hj)

end FormalDerivativeElementary
