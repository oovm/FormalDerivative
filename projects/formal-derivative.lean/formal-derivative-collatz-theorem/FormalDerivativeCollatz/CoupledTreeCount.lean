import FormalDerivativeCollatz.CoupledTreeEntry

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A shifted value with a short auxiliary label distinguishes the
chosen sources. The low-odd part then has a smaller image alphabet. -/
theorem shift_label_count {A : Finset ℕ} {v a : ℕ → ℕ}
    (r : ℕ) (hu : ∀ i ∈ A, v i < 32^r) (hv : Set.InjOn v A)
    (hd : ∀ i ∈ A, ∀ j ∈ A, shortcut^[5*r] (v i) = shortcut^[5*r] (v j) →
      min (a i) (5*r) = min (a j) (5*r) → i = j) :
    A.card ≤ 31^r + 2*27^r*(5*r+1) := by
  let L := A.filter fun i => oddSteps (5*r) (v i) ≤ 3*r
  have hL : L ⊆ A := filter_subset _ _
  have hH : (A \ L).card ≤ 31^r := by
    rw [← card_image_of_injOn (hv.mono (show (↑(A \ L) : Set ℕ) ⊆ ↑A from sdiff_subset))]
    apply many_odd_card
    · intro u h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_range.mpr (hu i (mem_sdiff.mp hi).1)
    · intro u h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hb⟩ := mem_sdiff.mp hi
      exact le_of_not_ge (fun hl => hb (mem_filter.mpr ⟨ha, hl⟩))
  let f := fun i => (shortcut^[5*r] (v i), min (a i) (5*r))
  have hi : Set.InjOn f L := by
    intro i hi j hj h
    exact hd i (hL hi) j (hL hj) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hb : L.image f ⊆ range (2*27^r) ×ˢ range (5*r+1) := by
    intro u h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_range.mpr (shortcut_small_of_few_odd (hu i (hL hi))
      (mem_filter.mp hi).2), mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))⟩
  have hl := card_le_card hb
  rw [card_image_of_injOn hi, card_product, card_range, card_range] at hl
  have := card_sdiff_add_card_eq_card hL
  omega

/-- Choose a source separately at each distinct entry point. Fast and
slow entries share the same bound, regardless of the arrival times. -/
theorem entry_source_card {S : Set ℕ} (hs : ForwardSpine S)
    {A : Finset ℕ} {z v a : ℕ → ℕ} (hz : Set.InjOn z A)
    (he : ∀ i ∈ A, FirstEntry S (v i) (a i) (z i))
    (r : ℕ) (hu : ∀ i ∈ A, v i < 32^r) :
    A.card ≤ 31^r + 2*27^r*(5*r+1) := by
  apply shift_label_count (a := a) r hu
  · intro i hi j hj h
    have h₁ := he i hi
    rw [h] at h₁
    exact hz hi hj (h₁.unique (he j hj)).2
  exact fun i hi j hj h₁ h₂ => hz hi hj ((he i hi).decode hs (he j hj) h₁ h₂)

theorem entry_source_power {S : Set ℕ} (hs : ForwardSpine S)
    {A : Finset ℕ} {z v a : ℕ → ℕ} (hz : Set.InjOn z A)
    (he : ∀ i ∈ A, FirstEntry S (v i) (a i) (z i))
    (r : ℕ) (hu : ∀ i ∈ A, v i < 32^r) : A.card ≤ 69*31^r := by
  have h (n : ℕ) : 27^n*(5*n+1) ≤ 34*31^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hle := Nat.pow_le_pow_left (by decide : 27 ≤ 31) n
      rw [pow_succ 27, pow_succ 31,
        show 27^n*27*(5*(n+1)+1) = 27*(27^n*(5*n+1)) + 135*27^n by ring]
      omega
  have hh := entry_source_card hs hz he r hu
  rw [mul_assoc 2] at hh
  have := h r
  omega

end FormalDerivativeCollatz.Coupling
