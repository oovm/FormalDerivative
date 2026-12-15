import FormalDerivativeCollatz.CoupledTileCuts

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- During an exact stretch of an edit alignment, the shift between the
    two real positions stays positive if it exceeds the whole edit budget. -/
theorem tile_overlap_period {x s h u v l k : ℕ} (hk : k < h)
    (hu : u ≤ v+k) (hv : v ≤ u+k)
    (he : ∀ j < l, shortcut^[s+u+j] x % 2 = shortcut^[s+h+v+j] x % 2) :
    ∃ r, 0 < r ∧ r ≤ h+k ∧ ∀ j < l,
      shortcut^[s+u+j] x % 2 = shortcut^[s+u+j+r] x % 2 := by
  refine ⟨h+v-u,by omega,by omega,?_⟩
  intro j hj
  rw [show s+u+j+(h+v-u) = s+h+v+j by omega]
  exact he j hj

/-- All but the end of a short-period interval have high inputs on a
    nonreturning orbit. The actual multiplier is bounded by doubling. -/
theorem tile_period_high {x r h l : ℕ} (hl : r+h ≤ l)
    (hn : x ≠ shortcut^[r] x)
    (hw : ∀ j < l, shortcut^[j] x % 2 = shortcut^[j] (shortcut^[r] x) % 2) :
    2^h ≤ x := by
  by_contra! hs
  apply hn
  apply (parity_word_mod hw).eq_of_lt_of_lt
  · exact hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (tile_dip_tail hs (le_refl r)).trans_le (Nat.pow_le_pow_right (by decide) hl)

/-- A bin and a template together give a color. If a color admits no
    separated pair, at most k+1 of its starting positions survive. -/
theorem tile_tight_colors {ι : Type*} [Fintype ι] (S : Finset ℕ) (c : ℕ → ι)
    (k : ℕ) (hd : ∀ s ∈ S, ∀ t ∈ S, c s = c t → t ≤ s+k) :
    S.card ≤ Fintype.card ι * (k+1) := by
  classical
  let C (i : ι) := S.filter (fun s => c s = i)
  let base (i : ι) := if h : (C i).Nonempty then (C i).min' h else 0
  have hb (s : ℕ) (hs : s ∈ S) : base (c s) ≤ s ∧ s ≤ base (c s) + k := by
    have hm : s ∈ C (c s) := mem_filter.mpr ⟨hs,rfl⟩
    have h : (C (c s)).Nonempty := ⟨s,hm⟩
    have hp := mem_filter.mp ((C (c s)).min'_mem h)
    unfold base
    rw [dif_pos h]
    exact ⟨(C (c s)).min'_le s hm,hd _ hp.1 s hs hp.2⟩
  let f (s : ℕ) := (c s, s - base (c s))
  have hcard : S.card ≤ ((univ : Finset ι) ×ˢ range (k+1)).card := by
    apply card_le_card_of_injOn f
    · intro s hs
      have := hb s hs
      exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (by dsimp [f]; omega)⟩
    · intro s hs t ht he
      have hc : c s = c t := congrArg Prod.fst he
      have hm : s - base (c s) = t - base (c t) := congrArg Prod.snd he
      have h₁ := hb s hs
      have h₂ := hb t ht
      rw [hc] at h₁ hm
      omega
  simpa only [card_product,card_univ,card_range] using hcard

/-- Even overlapping windows cover all their starts and at least the
    final window's strict tail. -/
theorem tile_window_tail (S U : Finset ℕ) (h : S.Nonempty) (n : ℕ)
    (hw : ∀ s ∈ S, ∀ j ≤ n, s+j ∈ U) : S.card + n ≤ U.card := by
  let b := S.max' h
  let T := Ioc b (b+n)
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro s hs ht
    exact (not_lt_of_ge (S.le_max' s hs)) (mem_Ioc.mp ht).1
  have hsub : S ∪ T ⊆ U := by
    intro v hv
    rcases mem_union.mp hv with hs|ht
    · simpa using hw v hs 0 (Nat.zero_le n)
    · have he := mem_Ioc.mp ht
      have hm : b ∈ S := S.max'_mem h
      have hv' := hw b hm (v-b) (by omega)
      rwa [Nat.add_sub_of_le he.1.le] at hv'
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd] at hc
  simpa [T] using hc

end FormalDerivativeCollatz.Coupling
