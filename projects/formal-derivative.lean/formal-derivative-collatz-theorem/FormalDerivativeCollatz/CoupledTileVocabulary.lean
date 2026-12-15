import FormalDerivativeCollatz.CoupledTileGrowth

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Read an actual window, with no encoding or hashing. -/
def tileWindow (x n s : ℕ) (i : Fin n) : ℕ := shortcut^[s+i.val] x % 2

/-- At low positions two equal windows force an actual return. This
    compares positions in different excursions as well as in one. -/
theorem tile_low_injective {x b n : ℕ}
    (hd : Set.InjOn (fun s => shortcut^[s] x) (↑(range b) : Set ℕ)) :
    Set.InjOn (tileWindow x n)
      (↑((range b).filter fun s => shortcut^[s] x < 2^n) : Set ℕ) := by
  intro s hs t ht he
  obtain ⟨hs,hs'⟩ := mem_filter.mp hs
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  apply hd hs ht
  apply Nat.ModEq.eq_of_lt_of_lt _ hs' ht'
  apply parity_word_mod
  intro i hi
  have h := congrFun he ⟨i,hi⟩
  simpa only [tileWindow, add_comm s i, add_comm t i, iterate_add_apply] using h

/-- The number of distinct words bounds the total number of low
    positions, without any spacing condition on these positions. -/
theorem tile_low_card {x b n : ℕ}
    (hd : Set.InjOn (fun s => shortcut^[s] x) (↑(range b) : Set ℕ)) :
    ((range b).filter fun s => shortcut^[s] x < 2^n).card ≤
      ((range b).image (tileWindow x n)).card := by
  apply card_le_card_of_injOn (tileWindow x n)
  · intro s hs
    exact mem_image_of_mem _ (mem_filter.mp hs).1
  exact tile_low_injective hd

/-- Cover each position having an earlier copy, including all letters
    of its window. The uncovered part is no larger than the vocabulary. -/
theorem tile_copy_cover {x b n : ℕ} (U : Finset ℕ)
    (hex : ∃ s ∈ range b, ∃ t < s, tileWindow x (n+1) t = tileWindow x (n+1) s)
    (hu : ∀ s ∈ range b, (∃ t < s, tileWindow x (n+1) t = tileWindow x (n+1) s) →
      ∀ j ≤ n, s+j ∈ U) :
    b+n ≤ U.card + ((range b).image (tileWindow x (n+1))).card := by
  classical
  let w := tileWindow x (n+1)
  let R (s : ℕ) := ∃ t < s, w t = w s
  let S := (range b).filter R
  have hn : S.Nonempty := by
    obtain ⟨s,hs,ht⟩ := hex
    exact ⟨s,mem_filter.mpr ⟨hs,ht⟩⟩
  have hc := tile_window_tail S U hn n (by
    intro s hs
    exact hu s (mem_filter.mp hs).1 (mem_filter.mp hs).2)
  have hf : ((range b).filter fun s => ¬ R s).card ≤ ((range b).image w).card := by
    apply card_le_card_of_injOn w
    · intro s hs
      exact mem_image_of_mem w (mem_filter.mp hs).1
    intro s hs t ht he
    rcases lt_trichotomy s t with h|h|h
    · exact False.elim ((mem_filter.mp ht).2 ⟨s,h,he⟩)
    · exact h
    · exact False.elim ((mem_filter.mp hs).2 ⟨t,h,he.symm⟩)
  have he := card_filter_add_card_filter_not (s := range b) R
  rw [card_range] at he
  change b+n ≤ U.card + ((range b).image w).card
  dsimp only [S] at hc
  omega

/-- Accounting for many excursions. In the observation domain of length
    B each active interval spends r units outside the high set; an
    extension of length e is allowed at the right boundary. -/
theorem tile_excursion_budget {B e r M P k : ℝ}
    (hr : 0 ≤ r) (hm : r ≤ M) (hk : k*r ≤ P+e)
    (hb : B ≤ P + k*(M-r)) :
    (B+e)*r ≤ (P+e)*M := by
  have h₁ := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hm)
  have h₂ := mul_le_mul_of_nonneg_right hb hr
  nlinarith only [h₁,h₂]

end FormalDerivativeCollatz.Coupling
