import FormalDerivativeCollatz.CoupledGainVisit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j k t : ℕ}

/-- Once two equal observations bracket the earlier starting time,
    the same offset can be cancelled. No global injectivity is required. -/
theorem gain_cancel_offset (h : ∀ r, 2^a r*x (r+1) = 3*x r+1)
    (ho : ∀ r, Odd (x r)) (hi : k+t ≤ i) (hj : k+t ≤ j)
    (he : x (k+t) = x (i+t)) (hf : x (k+t) = x (j+t)) : x i = x j := by
  have ha := odd_repeat_shift h ho he (j-(k+t))
  have hb := odd_repeat_shift h ho hf (i-(k+t))
  rw [Nat.add_sub_of_le hj] at ha
  rw [Nat.add_sub_of_le hi] at hb
  rw [show j+t+(i-(k+t)) = i+t+(j-(k+t)) by omega] at hb
  exact hb.trans ha.symm

/-- Encode a row by one low input, its offset and the distance from
    its first occurrence truncated at that offset. This recovers the
    original state even if different starting points merge. -/
theorem gain_low_card (h : ∀ r, 2^a r*x (r+1) = 3*x r+1)
    (ho : ∀ r, Odd (x r)) (S : Finset ℕ) (hi : Set.InjOn x ↑S)
    {d B : ℕ} (hv : ∀ i ∈ S, ∃ t < d, x (i+t) ≤ B) :
    S.card ≤ d*((B+1)*d) := by
  classical
  let V := fun i => (range d).filter fun t => x (i+t) ≤ B
  have hn (i : ℕ) (hi : i ∈ S) : (V i).Nonempty := by
    obtain ⟨t,ht,hm⟩ := hv i hi
    exact ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,hm⟩⟩
  let u := fun i => if hi : i ∈ S then (V i).min' (hn i hi) else 0
  have hu (i : ℕ) (ha : i ∈ S) : u i < d ∧ x (i+u i) ≤ B := by
    have ht : u i ∈ V i := by simp only [u,dite_eq_left ha]; exact min'_mem _ _
    exact ⟨mem_range.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  let F := fun i => ∃ k : ℕ, x (k+u i) = x (i+u i)
  have hf (i : ℕ) : F i := ⟨i,rfl⟩
  let first := fun i => Nat.find (hf i)
  have he (i : ℕ) : x (first i+u i) = x (i+u i) := Nat.find_spec (hf i)
  have hl (i : ℕ) : first i ≤ i := Nat.find_min' (hf i) rfl
  let code := fun i => (u i,x (i+u i),min (u i) (i-first i))
  have hc : S.card ≤ (range d ×ˢ (range (B+1) ×ˢ range d)).card := by
    apply card_le_card_of_injOn code
    · intro i ha
      obtain ⟨ht,hb⟩ := hu i ha
      exact mem_product.mpr ⟨mem_range.mpr ht,mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le hb),mem_range.mpr ((min_le_left _ _).trans_lt ht)⟩⟩
    intro i ha j hb hh
    obtain ⟨ht,hh⟩ := Prod.mk.inj hh
    obtain ⟨hy,hd⟩ := Prod.mk.inj hh
    have hm : first i = first j := by
      apply le_antisymm
      · apply Nat.find_min' (hf i)
        rw [hy,ht,he]
      apply Nat.find_min' (hf j)
      rw [← hy,← ht,he]
    have hi' := hl i
    have hj' := hl j
    by_cases hh : i = j
    · exact hh
    apply hi ha hb
    apply gain_cancel_offset (k := first i) (t := u i) h ho (by omega) (by omega) (he i)
    rw [ht,hm,he]
  simpa only [card_product,card_range] using hc

end FormalDerivativeCollatz.Coupling
