import FormalDerivativeCollatz.CoupledSpectrumDecode

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem prefix_odds_le (k v : ℕ) : oddSteps k v ≤ k := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih => rw [oddSteps_succ]; omega

/-- Simultaneously count distinct arrival derivatives at all first entry
points. Even inside one inverse tree the two clocks can vary freely. -/
theorem spectrum_card {ι : Type*} {A : Finset ι} {S : Set ℕ} (hs : ForwardSpine S)
    {v a z : ι → ℕ} (hd : DistinctEntries A v a z)
    (he : ∀ i ∈ A, FirstEntry S (v i) (a i) (z i))
    (r : ℕ) (hu : ∀ i ∈ A, v i < 32^r) :
    A.card ≤ 31^r + 2*27^r*(5*r+1)^2 := by
  classical
  let L := A.filter fun i => oddSteps (5*r) (v i) ≤ 3*r
  have hL : L ⊆ A := filter_subset _ _
  have hv := hd.sources he
  have hH : (A \ L).card ≤ 31^r := by
    rw [← card_image_of_injOn (hv.mono (show (↑(A \ L) : Set ι) ⊆ ↑A from sdiff_subset))]
    apply many_odd_card
    · intro u h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_range.mpr (hu i (mem_sdiff.mp hi).1)
    · intro u h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hb⟩ := mem_sdiff.mp hi
      exact le_of_not_ge (fun hl => hb (mem_filter.mpr ⟨ha, hl⟩))
  let f := fun i => (shortcut^[5*r] (v i), min (a i) (5*r), oddSteps (5*r) (v i))
  have hi : Set.InjOn f L := by
    intro i hi j hj h
    simp only [f, Prod.mk.injEq] at h
    apply hd (hL hi) (hL hj)
    simp only [Prod.mk.injEq]
    exact (he i (hL hi)).decode_clocks hs (he j (hL hj)) h.1 h.2.1 h.2.2
  have hb : L.image f ⊆ range (2*27^r) ×ˢ (range (5*r+1) ×ˢ range (5*r+1)) := by
    intro u h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_range.mpr (shortcut_small_of_few_odd (hu i (hL hi))
      (mem_filter.mp hi).2), mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (min_le_right _ _)), mem_range.mpr
      (Nat.lt_succ_of_le (prefix_odds_le _ _))⟩⟩
  have hl := card_le_card hb
  rw [card_image_of_injOn hi, card_product, card_product, card_range, card_range, ← sq] at hl
  have := card_sdiff_add_card_eq_card hL
  omega

end FormalDerivativeCollatz.Coupling
