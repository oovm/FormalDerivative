module

public import FormalDerivativeElementary.ExponentialCellChoice
import Mathlib.Tactic

public section

/-! A deterministic choice on all cells by induction on the product of exponential losses. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- Freeze one lift per cell. Remaining cells are first charged at their
discounted means, so the minimizer does not depend on any individual test. -/
theorem choose_exp_cells {α ι κ : Type*} (A : Finset α) (S : Finset ι) (I : Finset κ)
    (p : κ → α → ℝ) (X : κ → ι → α → ℝ) (r : ι → ℝ) {t D : ℝ}
    (hA : A.Nonempty) (ht : 0 ≤ t) (hp : ∀ i ∈ I, ∀ a ∈ A, 0 ≤ p i a)
    (hm : ∀ i ∈ I, ∑ a ∈ A, p i a ≤ 1) (hr : ∀ j ∈ S, 0 ≤ r j)
    (hx : ∀ i ∈ I, ∀ j ∈ S, ∀ a ∈ A, X i j a ∈ Set.Icc (0:ℝ) D) :
    ∃ f : κ → α, (∀ i, f i ∈ A) ∧
      ∑ j ∈ S, r j * Real.exp (-(t * ∑ i ∈ I, X i j (f i))) ≤
      ∑ j ∈ S, r j * Real.exp (-(t*(1-t*D) * ∑ i ∈ I, ∑ a ∈ A, p i a * X i j a)) := by
  induction I using Finset.induction_on generalizing r with
  | empty =>
    obtain ⟨a,ha⟩ := hA
    exact ⟨fun _ => a,fun _ => ha,by simp⟩
  | @insert i I hi ih =>
    have h0 := mem_insert_self i I
    have hsub : I ⊆ insert i I := subset_insert _ _
    let M := fun j => ∑ k ∈ I, ∑ a ∈ A, p k a * X k j a
    let R := fun j => r j * Real.exp (-(t*(1-t*D)*M j))
    obtain ⟨a,ha,hcell⟩ := choose_exp_cell A S (p i) (X i) R hA ht (hp i h0) (hm i h0)
      (fun j hj => mul_nonneg (hr j hj) (Real.exp_pos _).le) (hx i h0)
    obtain ⟨f,hf,hrest⟩ := ih (fun j => r j * Real.exp (-(t*X i j a)))
      (fun k hk => hp k (hsub hk)) (fun k hk => hm k (hsub hk))
      (fun j hj => mul_nonneg (hr j hj) (Real.exp_pos _).le) (fun k hk => hx k (hsub hk))
    let g := Function.update f i a
    refine ⟨g,fun k => ?_,?_⟩
    · by_cases h : k = i
      · simpa [g,h] using ha
      · simpa [g,h] using hf k
    have he (j : ι) : ∑ k ∈ insert i I, X k j (g k) = X i j a + ∑ k ∈ I, X k j (f k) := by
      rw [sum_insert hi,show g i = a from Function.update_self ..]
      exact congrArg _ (sum_congr rfl fun k hk => by
        rw [show g k = f k from Function.update_of_ne (ne_of_mem_of_not_mem hk hi) _ _])
    simp only [he,sum_insert hi,mul_add,neg_add,Real.exp_add,← mul_assoc]
    apply hrest.trans
    unfold R M at hcell
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hcell

end FormalDerivativeElementary
