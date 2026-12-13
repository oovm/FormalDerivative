module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

public section

/-! Distinct separated intervals charge distinct marks; the remaining starts admit a common witness with a cardinality guarantee. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

@[expose] def spacedStarts (S : Finset ℝ) (w : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → x+w < y

theorem spacedStarts.subset {S U : Finset ℝ} {w : ℝ} (hs : spacedStarts S w)
    (hu : U ⊆ S) : spacedStarts U w :=
  fun x hx y hy => hs x (hu hx) y (hu hy)

theorem spacedStarts.clear {S : Finset ℝ} {w : ℝ} (hs : spacedStarts S w) (M : Finset ℝ) :
    ∃ U ⊆ S, S.card ≤ U.card + M.card ∧
      ∀ x ∈ U, ∀ t ∈ Set.Icc x (x+w), t ∉ M := by
  let U := S.filter fun x => ∀ t ∈ Set.Icc x (x+w), t ∉ M
  have hu : U ⊆ S := filter_subset _ _
  have hb : ∀ x ∈ S \ U, ∃ t ∈ M, x ≤ t ∧ t ≤ x+w := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    simp only [U,mem_filter,hx,true_and] at hx'
    push Not at hx'
    obtain ⟨t,ht,ht'⟩ := hx'
    exact ⟨t,ht',ht⟩
  choose! f hf using hb
  have hcard : (S \ U).card ≤ M.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun x hx => (hf x hx).1
    intro x hx y hy he
    have h₁ := (hf x hx).2
    have h₂ := (hf y hy).2
    have hx' := (mem_sdiff.mp hx).1
    have hy' := (mem_sdiff.mp hy).1
    rcases lt_trichotomy x y with h | h | h
    · linarith only [h₁.2,h₂.1,he,hs x hx' y hy' h]
    · exact h
    · linarith only [h₂.2,h₁.1,he,hs y hy' x hx' h]
  rw [card_sdiff_of_subset hu] at hcard
  exact ⟨U,hu,by omega,fun _ hx => (mem_filter.mp hx).2⟩

theorem common_interval_witness {G : Type*} [Fintype G] [Nonempty G] (S : Finset ℝ)
    (P : G → ℝ → Prop) (h : ∀ x ∈ S, ∃ g, P g x) :
    ∃ g : G, ∃ U ⊆ S, S.card ≤ Fintype.card G * U.card ∧ ∀ x ∈ U, P g x := by
  choose! f hf using h
  let F := fun g => S.filter fun x => f x = g
  obtain ⟨g,_,hm⟩ := univ.exists_max_image (fun g : G => (F g).card) univ_nonempty
  refine ⟨g,F g,filter_subset _ _,?_,?_⟩
  · have hsub : S ⊆ univ.biUnion F := by
      intro x hx
      exact mem_biUnion.mpr ⟨f x,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
    exact (card_le_card hsub).trans (card_biUnion_le.trans
      ((Finset.sum_le_sum hm).trans (by simp)))
  · intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    exact he ▸ hf x hx'

end FormalDerivativeElementary
