import FormalDerivativeCollatz.SeedMinimum

/-! Quantifiers for one fixed entry versus a new witness at every depth. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false

theorem minSeed_stable_of_bounded {B : ℕ} (hb : ∀ k, minSeed k ≤ B) :
    ∃ K, ∀ k ≥ K, minSeed k = minSeed K := by
  classical
  have he : ∃ d, ∃ k, B-minSeed k = d := ⟨_,0,rfl⟩
  obtain ⟨K,hK⟩ := Nat.find_spec he
  refine ⟨K,fun k hk => ?_⟩
  have hl := Nat.find_min' he (show ∃ j, B-minSeed j = B-minSeed k from ⟨k,rfl⟩)
  have := minSeed_mono hk
  have := hb k
  omega

theorem minSeed_stable_iff (K : ℕ) :
    (∀ k ≥ K, minSeed k = minSeed K) ↔ ∀ k, SeedPrefix (minSeed K) k := by
  constructor
  · intro h k
    have he := minSeed_spec (max k K)
    rw [h _ (le_max_right _ _)] at he
    exact he.shorten (le_max_left _ _)
  · exact fun h k hk => le_antisymm (minSeed_le (h k)) (minSeed_mono hk)

theorem mixed_exists_iff_bounded_minSeed :
    (∃ y, MixedEntry y) ↔ ∃ B, ∀ k, minSeed k ≤ B := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨m,_,h⟩ := (mixed_entry_iff_seed y).mp hy
    exact ⟨m,fun k => minSeed_le (h k)⟩
  · rintro ⟨B,hb⟩
    obtain ⟨K,hK⟩ := minSeed_stable_of_bounded hb
    have ht := (minSeed_stable_iff K).mp hK
    have hp := (ht 0).1
    have hd := (ht 0).2.1
    exact ⟨3*minSeed K-7,(mixed_entry_iff_seed _).mpr ⟨minSeed K,by omega,ht⟩⟩

theorem no_mixed_iff_minSeed_jumps :
    (∀ y, ¬ MixedEntry y) ↔ ∀ K, ∃ k ≥ K, minSeed k < minSeed (k+1) := by
  rw [← not_exists,mixed_exists_iff_bounded_minSeed]
  constructor
  · intro h K
    by_contra! hn
    apply h
    refine ⟨minSeed K,fun k => ?_⟩
    rcases le_total k K with hk|hk
    · exact minSeed_mono hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hn k hk).trans ih
  · rintro h ⟨B,hB⟩
    obtain ⟨K,hK⟩ := minSeed_stable_of_bounded hB
    obtain ⟨k,hk,hl⟩ := h K
    rw [hK k hk,hK (k+1) (by omega)] at hl
    exact hl.false

end FormalDerivativeCollatz
