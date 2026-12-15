import FormalDerivativeCollatz.CoupledSlopeBreak

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- Uniform over the length of a finite injective segment, with no
hypothesis on what the orbit does after the end of the segment. -/
theorem strict_step_count {x n : ℕ} (hx : 0 < x)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iic n))
    (A : Finset ℕ) (ha : ∀ t ∈ A, t < n ∧ advantage x t < advantage x (t+1)) :
    A.card ≤ 2 * ⌈exp (log x + joinError 0)⌉₊ := by
  classical
  choose v s hv hm hd hg using advantage_source hx
  let f : ℕ → ℕ × ℕ × ℕ := fun t => (v (t+1), t+1, s (t+1))
  have hin : Injective f := by
    intro a b h
    exact Nat.succ.inj (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h)
  have hh : ∀ p ∈ A.image f, 0 < p.1 ∧ FreshMeeting x p.2.1 p.1 p.2.2 ∧
      0 ≤ gain p.1 p.2.2 - gain x p.2.1 := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨hl, hu⟩ := ha t ht
    have hi' := hi.mono (Set.Iic_subset_Iic.mpr (show t+1 ≤ n by omega))
    exact ⟨hv _, strict_step_fresh hx (hv _) hi' hu (hm _) (hg _),
      (advantage_nonneg hx _).trans_eq (hd _).symm⟩
  simpa only [card_image_of_injective _ hin, sub_zero] using fresh_competition_count hx 0 _ hh

/-- On a finite segment the entire sum of strict log improvements is
paid for by the start and the actual affine error on that segment. -/
theorem advantage_budget {x n p : ℕ} (hx : 0 < x)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio n))
    (hf : ∀ j < n, 32^p ≤ shortcut^[j] x) :
    ∑ t ∈ range n, (advantage x (t+1) - advantage x t) ≤
      log x + joinError p - bestGain x := by
  obtain ⟨v, s, hv, hm, hd, _⟩ := advantage_source hx n
  rw [sum_range_sub, show advantage x 0 = bestGain x by simp [advantage, gain_zero],
    ← hd, ← clockForm_eq_gain, meet_error_balance hm.symm]
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  linarith [log_nonneg hv', (pathError_between hv s).1, pathError_tail hx hi hf]

end FormalDerivativeCollatz.Coupling
