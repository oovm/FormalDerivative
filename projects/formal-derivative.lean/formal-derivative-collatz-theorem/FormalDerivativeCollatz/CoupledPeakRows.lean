import FormalDerivativeCollatz.CoupledPeakScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- A single exceptional set works for every length, word, and target. -/
theorem WordScale.exceptions {X A q L : ℕ} (s : WordScale X A q)
    (hc : ∀ v, ¬EdgePacking X L v) :
    ∃ E : Finset ℕ, E.card < (gridOrder X).sqrt/8 ∧
      ∀ u, BranchPoint A (4*(gridOrder X).sqrt) q u → u ∉ E → ¬UnmergedEdge L u := by
  let E := (Finset.range (2*X+1)).filter (fun u =>
    BranchPoint A (4*(gridOrder X).sqrt) q u ∧ UnmergedEdge L u)
  refine ⟨E,independent_unmerged_bound hc E ?_ ?_,?_⟩
  · intro u h
    obtain ⟨_,hu,he⟩ := mem_filter.mp h
    obtain ⟨hl,hr,hw⟩ := s.loc u hu
    exact ⟨hl,hr,hw,he⟩
  · intro u hu v hv hn
    exact s.apart u v (mem_filter.mp hu).2.1 (mem_filter.mp hv).2.1 hn L
  · intro u hu hn he
    have := (s.loc u hu).2.1
    exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega),hu,he⟩)

/-- Outside fewer than d/8 targets, every prescribed word has a left neighbor
    that reaches one by the same deadline. The graph bound is a hypothesis. -/
theorem WordScale.complete_rows {X A q L m : ℕ} (s : WordScale X A q)
    (hc : ∀ v, ¬EdgePacking X L v) (hm : wordCost m ≤ q) :
    let d := (gridOrder X).sqrt
    ∃ Z : Finset ℕ, 2^(q-wordCost m) < Z.card+d/8 ∧
      ∀ y ∈ Z, ∀ f : Fin m → Fin 2, ∃ u : ℕ, WordPoint A (4*d) q m f u ∧
        ordinary^[A+8*wordCost m] (u+1) = y ∧ ByTick u (L+(A+7*q+4*d)+1) := by
  intro d
  obtain ⟨Y,hY,hy⟩ := s.targets hm
  obtain ⟨E,hE,he⟩ := s.exceptions hc
  let g := fun u : ℕ => ordinary^[A+8*wordCost m] (u+1)
  refine ⟨Y \ E.image g,?_,?_⟩
  · have hb : (E.image g).card < d/8 := card_image_le.trans_lt hE
    have hh := le_card_sdiff (E.image g) Y
    omega
  · intro y h f
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    obtain ⟨u,hu,ht⟩ := hy y ha f
    have hn : u ∉ E := fun h' => hb (mem_image.mpr ⟨u,h',ht⟩)
    exact ⟨u,hu,ht,edge_transmits_hit ⟨_,le_rfl,hu.first.1⟩ (he u hu.branch hn)⟩

theorem eventual_word_scales : ∀ᶠ X : ℕ in atTop, ∃ A q, WordScale X A q := by
  filter_upwards [eventually_ge_atTop 1,tendsto_atTop.mp meshOrder_tendsto 12]
    with X hx hk using word_scale hx hk

end FormalDerivativeCollatz.Coupling
