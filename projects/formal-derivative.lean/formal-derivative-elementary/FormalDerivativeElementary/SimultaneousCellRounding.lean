module

public import FormalDerivativeElementary.ExponentialCellFamily
import Mathlib.Tactic

public section

/-! One assignment meets all thresholds when the exponential budget is below one. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- The threshold and the expected score may vary by test. A single bad test
would by itself contribute at least one to the exponential sum. -/
theorem round_cell_scores {α ι κ : Type*} (A : Finset α) (S : Finset ι) (I : Finset κ)
    (p : κ → α → ℝ) (X : κ → ι → α → ℝ) (b : ι → ℝ) {t D : ℝ}
    (hA : A.Nonempty) (ht : 0 < t) (hp : ∀ i ∈ I, ∀ a ∈ A, 0 ≤ p i a)
    (hm : ∀ i ∈ I, ∑ a ∈ A, p i a ≤ 1)
    (hx : ∀ i ∈ I, ∀ j ∈ S, ∀ a ∈ A, X i j a ∈ Set.Icc (0:ℝ) D)
    (hbudget : ∑ j ∈ S, Real.exp (t * (b j -
      (1-t*D) * ∑ i ∈ I, ∑ a ∈ A, p i a * X i j a)) < 1) :
    ∃ f : κ → α, (∀ i, f i ∈ A) ∧ ∀ j ∈ S, b j < ∑ i ∈ I, X i j (f i) := by
  obtain ⟨f,hf,h⟩ := choose_exp_cells A S I p X (fun j => Real.exp (t*b j)) hA ht.le hp hm
    (fun j _ => (Real.exp_pos _).le) hx
  have hlt' : (∑ j ∈ S, Real.exp (t*b j) *
      Real.exp (-(t*(1-t*D) * ∑ i ∈ I, ∑ a ∈ A, p i a * X i j a))) < 1 := by
    simp_rw [← Real.exp_add,← sub_eq_add_neg,mul_assoc t (1-t*D),← mul_sub]
    exact hbudget
  have hlt := h.trans_lt hlt'
  refine ⟨f,hf,?_⟩
  intro j hj
  have hsingle := (single_le_sum (f := fun l => Real.exp (t*b l) *
    Real.exp (-(t * ∑ i ∈ I, X i l (f i))))
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hj).trans_lt hlt
  rw [← Real.exp_add,Real.exp_lt_one_iff,← sub_eq_add_neg,← mul_sub] at hsingle
  exact sub_neg.mp (neg_of_mul_neg_right hsingle ht.le)

/-- Uniform slack pays only for the number of distinct tests. -/
theorem round_cell_scores_of_margin {α ι κ : Type*} (A : Finset α) (S : Finset ι) (I : Finset κ)
    (p : κ → α → ℝ) (X : κ → ι → α → ℝ) {t D b δ : ℝ}
    (hA : A.Nonempty) (ht : 0 < t) (hp : ∀ i ∈ I, ∀ a ∈ A, 0 ≤ p i a)
    (hm : ∀ i ∈ I, ∑ a ∈ A, p i a ≤ 1)
    (hx : ∀ i ∈ I, ∀ j ∈ S, ∀ a ∈ A, X i j a ∈ Set.Icc (0:ℝ) D)
    (hgap : ∀ j ∈ S, b + δ ≤ (1-t*D) * ∑ i ∈ I, ∑ a ∈ A, p i a * X i j a)
    (hsize : (S.card:ℝ) < Real.exp (t*δ)) :
    ∃ f : κ → α, (∀ i, f i ∈ A) ∧ ∀ j ∈ S, b < ∑ i ∈ I, X i j (f i) := by
  refine round_cell_scores A S I p X (fun _ => b) hA ht hp hm hx ?_
  calc
    _ ≤ ∑ _j ∈ S, Real.exp (-(t*δ)) := by
      refine sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
      linarith only [mul_le_mul_of_nonneg_left (hgap j hj) ht.le]
    _ < 1 := by
      rw [sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
      exact hsize

end FormalDerivativeElementary
