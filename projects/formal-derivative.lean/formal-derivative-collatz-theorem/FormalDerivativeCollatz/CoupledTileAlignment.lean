import FormalDerivativeCollatz.CoupledTileVocabulary

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A chain of exact matches, with at most one edit between consecutive
    runs. Empty runs permit consecutive edits. The states at aligned
    starts must differ, as happens for a shift larger than the edit cost. -/
theorem tile_alignment_low {x y h k : ℕ} (hx : x < 2^h) (hy : y < 2^h)
    (u v l : ℕ → ℕ) (hu : u 0 = 0) (hv : v 0 = 0)
    (hn : ∀ i ≤ k, shortcut^[u i] x ≠ shortcut^[v i] y)
    (hw : ∀ i ≤ k, ∀ j < l i, shortcut^[j] (shortcut^[u i] x) % 2 =
      shortcut^[j] (shortcut^[v i] y) % 2)
    (hs : ∀ i < k, max (u (i+1)) (v (i+1)) ≤ max (u i) (v i) + l i + 1) :
    max (u k) (v k) + l k + h < 2^(k+1)*h := by
  have hrun (i : ℕ) (hi : i ≤ k) : l i < max (u i) (v i) + h :=
    tile_edit_stretch hx hy (hn i hi) (hw i hi)
  have bound (i : ℕ) (hi : i ≤ k) : max (u i) (v i) + h ≤ 2^i*h := by
    induction i with
    | zero => simp [hu,hv]
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := hs i hi
      have h₃ := hrun i (by omega)
      rw [pow_succ',mul_assoc]
      omega
  have := bound k (le_refl k)
  have := hrun k (le_refl k)
  rw [pow_succ',mul_assoc]
  omega

/-- In a prefix with distinct states, any choice of aligned positions
    still gives different states if the original starts were separated
    by more than the whole edit budget. -/
theorem tile_alignment_distinct {x N s t k u v : ℕ}
    (hd : Set.InjOn (fun i => shortcut^[i] x) (↑(range (N+1)) : Set ℕ))
    (hst : s+k < t) (hs : s+u ≤ N) (ht : t+v ≤ N) (hu : u ≤ v+k) :
    shortcut^[u] (shortcut^[s] x) ≠ shortcut^[v] (shortcut^[t] x) := by
  rw [← iterate_add_apply, ← iterate_add_apply]
  intro he
  have he' := hd (show u+s ∈ range (N+1) from mem_range.mpr (by omega))
    (show v+t ∈ range (N+1) from mem_range.mpr (by omega)) he
  omega

/-- Only the earliest cluster in each template class need be left
    uncovered. The cost depends on the edit radius, not on the number
    of back references used by the original coloring. -/
theorem tile_colored_cover {ι : Type*} [Fintype ι] (c : ℕ → ι)
    (b n k : ℕ) (U : Finset ℕ)
    (hex : ∃ t ∈ range b, ∃ s, s+k < t ∧ c s = c t)
    (hu : ∀ t ∈ range b, (∃ s, s+k < t ∧ c s = c t) → ∀ j ≤ n, t+j ∈ U) :
    b+n ≤ U.card + Fintype.card ι * (k+1) := by
  classical
  let R (t : ℕ) := ∃ s, s+k < t ∧ c s = c t
  let S := (range b).filter R
  have hn : S.Nonempty := by
    obtain ⟨s,hs,ht⟩ := hex
    exact ⟨s,mem_filter.mpr ⟨hs,ht⟩⟩
  have hc := tile_window_tail S U hn n (by
    intro s hs
    exact hu s (mem_filter.mp hs).1 (mem_filter.mp hs).2)
  have hf := tile_tight_colors ((range b).filter fun t => ¬ R t) c k (by
    intro s _ t ht he
    exact le_of_not_gt fun h => (mem_filter.mp ht).2 ⟨s,h,he⟩)
  have he := card_filter_add_card_filter_not (s := range b) R
  rw [card_range] at he
  dsimp only [S] at hc
  omega

end FormalDerivativeCollatz.Coupling
