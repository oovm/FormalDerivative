import Mathlib.Analysis.PSeries
import FormalDerivativeCollatz.CoupledSpectrumAll

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The position of a positive source among the sources of the same
type cannot exceed the source itself. -/
theorem entry_rank_le {S : Set ℕ} {i a z : ℕ} (hi : 0 < i) :
    (earlierSources S i a z).card + 1 ≤ i := by
  have h : earlierSources S i a z ⊆ Ico 1 i := by
    intro j hj
    obtain ⟨hl, hp, _⟩ := earlierSources_mem.mp hj
    exact mem_Ico.mpr ⟨hp, hl⟩
  have hh := card_le_card h
  rw [Nat.card_Ico] at hh
  omega

/-- Whenever every positive integer enters S, the dyadic condition on
a decreasing rank weight is necessary as well as sufficient. -/
theorem all_rank_iff {S : Set ℕ} (hs : ForwardSpine S)
    {a z : ℕ → ℕ} (he : ∀ i, 0 < i → FirstEntry S i (a i) (z i))
    {h : ℕ → ℝ} (hn : ∀ i, 0 ≤ h i) (hm : Antitone h) :
    Summable (rankTerm S a z h) ↔ Summable (fun r : ℕ => h (2^r)) := by
  refine ⟨fun ht => ?_, all_rank_summable hs he hn hm⟩
  let f : ℕ → ℝ := fun i => h i / i
  have hp : ∀ i, 0 ≤ f i := fun i => div_nonneg (hn i) (Nat.cast_nonneg _)
  have hf : Summable f := by
    refine Summable.of_nonneg_of_le hp ?_ ht
    intro i
    by_cases hi : 0 < i
    · exact div_le_div_of_nonneg_right (hm (entry_rank_le hi)) (Nat.cast_nonneg i)
    have : i = 0 := by omega
    simp [this, f, rankTerm]
  have ha : ∀ ⦃i j : ℕ⦄, 0 < i → i ≤ j → f j ≤ f i := by
    intro i j hi hij
    apply (div_le_div_of_nonneg_right (hm hij) (Nat.cast_nonneg j)).trans
    exact div_le_div_of_nonneg_left (hn i) (by positivity) (by exact_mod_cast hij)
  refine ((summable_condensed_iff_of_nonneg hp ha).mpr hf).congr ?_
  intro r
  dsimp [f]
  push_cast
  field_simp

end FormalDerivativeCollatz.Coupling
