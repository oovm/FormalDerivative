module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic

public section

/-! Compress a continuum of threshold tests while preserving both endpoint conventions. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

/-- Count both sides of each jump separately: equality at an endpoint may
change the score from both neighbouring open intervals. -/
@[expose] noncomputable def endpointRank (E : Finset ℝ) (x : ℝ) : ℕ :=
  (E.filter fun e => e < x).card + (E.filter fun e => e ≤ x).card

theorem endpointRank_same {E : Finset ℝ} {x y : ℝ} (h : endpointRank E x = endpointRank E y)
    {e : ℝ} (he : e ∈ E) : (e ≤ x ↔ e ≤ y) ∧ (x ≤ e ↔ y ≤ e) := by
  have aux (u v : ℝ) (hu : u ≤ v) (hh : endpointRank E u = endpointRank E v) :
      (e ≤ u ↔ e ≤ v) ∧ (u ≤ e ↔ v ≤ e) := by
    have ha : E.filter (fun t => t < u) ⊆ E.filter (fun t => t < v) :=
      fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,((mem_filter.mp ht).2).trans_le hu⟩
    have hb : E.filter (fun t => t ≤ u) ⊆ E.filter (fun t => t ≤ v) :=
      fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,((mem_filter.mp ht).2).trans hu⟩
    unfold endpointRank at hh
    have h₁ := card_le_card ha
    have h₂ := card_le_card hb
    have ea := eq_of_subset_of_card_le ha (by omega)
    have eb := eq_of_subset_of_card_le hb (by omega)
    have la := congrArg (fun F : Finset ℝ => e ∈ F) ea
    have lb := congrArg (fun F : Finset ℝ => e ∈ F) eb
    simp only [mem_filter,he,true_and,eq_iff_iff] at la lb
    exact ⟨lb,by simpa only [not_lt] using not_congr la⟩
  rcases le_total x y with hxy | hyx
  · exact aux x y hxy h
  · exact ⟨(aux y x hyx h.symm).1.symm,(aux y x hyx h.symm).2.symm⟩

/-- The representative is taken inside the requested set, which need not
contain its boundary and need not itself be a finite union of intervals. -/
theorem endpoint_representatives (E : Finset ℝ) (H : Set ℝ) :
    ∃ S : Finset ℝ, S.card ≤ 2*E.card+1 ∧ (∀ y ∈ S, y ∈ H) ∧
      ∀ x ∈ H, ∃ y ∈ S, ∀ e ∈ E, (e ≤ x ↔ e ≤ y) ∧ (x ≤ e ↔ y ≤ e) := by
  let R := (range (2*E.card+1)).filter fun k => ∃ y ∈ H, endpointRank E y = k
  have hR : ∀ k ∈ R, ∃ y ∈ H, endpointRank E y = k := fun _ hk => (mem_filter.mp hk).2
  choose! f hf hkey using hR
  refine ⟨R.image f,card_image_le.trans ((card_filter_le _ _).trans (card_range _).le),?_,?_⟩
  · intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact hf k hk
  · intro x hx
    have hk : endpointRank E x ∈ R := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_,x,hx,rfl⟩
      unfold endpointRank
      have h₁ := card_filter_le E (fun e => e < x)
      have h₂ := card_filter_le E (fun e => e ≤ x)
      omega
    exact ⟨_,mem_image_of_mem f hk,fun _ he => endpointRank_same (hkey _ hk).symm he⟩

end FormalDerivativeElementary
