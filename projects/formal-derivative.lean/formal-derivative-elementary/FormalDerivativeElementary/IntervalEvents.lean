module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

public section

/-! Locate an interval of positive signed mass using only the upward
and downward jumps of the integrand and the two outside endpoints. -/

namespace FormalDerivativeElementary
open MeasureTheory Finset
set_option autoImplicit false

/-- The half-open convention includes a jump at the left endpoint. -/
def FallsBetween (g : ℝ → ℝ) (s : Finset ℝ) (A B : ℝ) : Prop :=
  ∀ x y, A ≤ x → x ≤ y → y ≤ B → (∀ z ∈ s, z ∉ Set.Ico x y) → g y ≤ g x

private theorem slide_to_event {g : ℝ → ℝ} {A B x : ℝ} {s : Finset ℝ}
    (h : FallsBetween g s A B) (hx : x ∈ Set.Icc A B) :
    ∃ l ∈ Set.Icc A B, (l = A ∨ l = B ∨ l ∈ s) ∧ 0 ≤ ∫ t in l..x, g t := by
  rcases le_total 0 (g x) with hg | hg
  · let S := insert A (s.filter (fun t => t ∈ Set.Icc A x))
    obtain ⟨l,hl,hm⟩ := S.exists_max_image id ⟨A,mem_insert_self _ _⟩
    have hm' (z) (hz : z ∈ s) (hi : z ∈ Set.Icc A x) : z ≤ l :=
      hm z (mem_insert_of_mem (mem_filter.mpr ⟨hz,hi⟩))
    have he : l = A ∨ l ∈ s ∧ l ∈ Set.Icc A x := by simpa [S] using hl
    have hlx : l ∈ Set.Icc A x := he.elim (fun e => e.symm ▸ Set.left_mem_Icc.mpr hx.1) And.right
    refine ⟨l,⟨hlx.1,hlx.2.trans hx.2⟩,he.imp_right (fun h' => Or.inr h'.1),?_⟩
    rw [intervalIntegral.integral_of_le hlx.2]
    apply setIntegral_nonneg measurableSet_Ioc
    intro t ht
    have hat := hlx.1.trans ht.1.le
    refine hg.trans (h t x hat ht.2 hx.2 ?_)
    intro z hz hi
    exact (ht.1.trans_le hi.1).not_ge (hm' z hz ⟨hat.trans hi.1,hi.2.le⟩)
  · let S := insert B (s.filter (fun t => t ∈ Set.Icc x B))
    obtain ⟨l,hl,hm⟩ := S.exists_min_image id ⟨B,mem_insert_self _ _⟩
    have hm' (z) (hz : z ∈ s) (hi : z ∈ Set.Icc x B) : l ≤ z :=
      hm z (mem_insert_of_mem (mem_filter.mpr ⟨hz,hi⟩))
    have he : l = B ∨ l ∈ s ∧ l ∈ Set.Icc x B := by simpa [S] using hl
    have hxl : l ∈ Set.Icc x B := he.elim (fun e => e.symm ▸ Set.right_mem_Icc.mpr hx.2) And.right
    refine ⟨l,⟨hx.1.trans hxl.1,hxl.2⟩,Or.inr (he.imp_right And.left),?_⟩
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hxl.1,neg_nonneg]
    apply setIntegral_nonpos measurableSet_Ioc
    intro t ht
    have htb := ht.2.trans hxl.2
    refine (h x t hx.1 ht.1.le htb ?_).trans hg
    intro z hz hi
    exact (hi.2.trans_le ht.2).not_ge (hm' z hz ⟨hi.1,hi.2.le.trans htb⟩)

/-- Maximize the gain by moving the left endpoint to an upward jump
and the right endpoint to a downward jump, allowing the outer edges. -/
theorem integral_event_interval {g : ℝ → ℝ} {A B L U : ℝ} {s t : Finset ℝ}
    (hs : FallsBetween g s A B) (ht : FallsBetween (fun x => -g x) t A B)
    (hi : IntervalIntegrable g volume A B) (ha : A ≤ L) (hlu : L ≤ U) (hb : U ≤ B)
    (hp : 0 < ∫ x in L..U, g x) :
    ∃ l u : ℝ, A ≤ l ∧ l < u ∧ u ≤ B ∧ (l = A ∨ l ∈ s) ∧ (u = B ∨ u ∈ t) ∧
      (∫ x in L..U, g x) ≤ ∫ x in l..u, g x := by
  have hab := ha.trans (hlu.trans hb)
  have sub {x y : ℝ} (hx : x ∈ Set.Icc A B) (hy : y ∈ Set.Icc A B) :
      IntervalIntegrable g volume x y := hi.mono_set (by
    rw [Set.uIcc_of_le hab]
    exact Set.uIcc_subset_Icc hx hy)
  have hL : L ∈ Set.Icc A B := ⟨ha,hlu.trans hb⟩
  have hU : U ∈ Set.Icc A B := ⟨ha.trans hlu,hb⟩
  obtain ⟨l,hl,hel,hpl⟩ := slide_to_event (A := A) (B := U) (s := s) (g := g)
    (fun x y ha' hxy hy => hs x y ha' hxy (hy.trans hb)) ⟨ha,hlu⟩
  have hl' : l ∈ Set.Icc A B := ⟨hl.1,hl.2.trans hb⟩
  have h₁ : (∫ x in L..U, g x) ≤ ∫ x in l..U, g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (sub hl' hL) (sub hL hU)]
    exact le_add_of_nonneg_left hpl
  have hn : l ≠ U := by
    intro e
    have := hp.trans_le h₁
    rw [e,intervalIntegral.integral_same] at this
    exact lt_irrefl _ this
  obtain ⟨u,hu,heu,hpu⟩ := slide_to_event (A := l) (B := B) (s := t) (g := fun x => -g x)
    (fun x y ha' => ht x y (hl.1.trans ha')) ⟨hl.2,hb⟩
  rw [intervalIntegral.integral_neg,← intervalIntegral.integral_symm] at hpu
  have h₂ : (∫ x in l..U, g x) ≤ ∫ x in l..u, g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (sub hl' hU)
      (sub hU ⟨hl.1.trans hu.1,hu.2⟩)]
    exact le_add_of_nonneg_right hpu
  have hne : u ≠ l := by
    intro e
    have := hp.trans_le (h₁.trans h₂)
    rw [e,intervalIntegral.integral_same] at this
    exact lt_irrefl _ this
  exact ⟨l,u,hl.1,lt_of_le_of_ne hu.1 hne.symm,hu.2,
    hel.imp_right (fun h => h.resolve_left hn),heu.resolve_left hne,h₁.trans h₂⟩

end FormalDerivativeElementary
