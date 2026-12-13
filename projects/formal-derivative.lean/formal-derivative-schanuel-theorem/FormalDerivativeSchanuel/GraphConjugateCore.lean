import FormalDerivativeSchanuel.GraphExpSpan

/-! Intersect *rational spans*, not lists of generators. A basis
adapted to this intersection isolates exactly the removable directions. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex Submodule

noncomputable def conjugateCore (V : Submodule ℚ ℂ) : Submodule ℚ ℂ :=
  V ⊓ span ℚ (conj '' (V : Set ℂ))

theorem free_outside_core {V : Submodule ℚ ℂ} {B C : Set ℂ}
    (hb : B ⊆ V) (hi : LinearIndepOn ℚ id B) (hc : C ⊆ B)
    (hw : span ℚ C = conjugateCore V) {b : ℂ} (h : b ∈ B) (hn : b ∉ conjugateCore V) :
    b ∉ span ℚ ((B \ {b}) ∪ conj '' B) := by
  rw [span_union]
  intro hm
  obtain ⟨p,hp,q,hq,he⟩ := mem_sup.mp hm
  have hpV : p ∈ V := (span_le.mpr (Set.sdiff_subset.trans hb)) hp
  have hqW : q ∈ conjugateCore V := by
    refine ⟨?_,span_mono (Set.image_mono hb) hq⟩
    rw [show q = b-p by rw [← he]; abel]
    exact V.sub_mem (hb h) hpV
  have hc' : C ⊆ B \ {b} := by
    intro c hh
    refine ⟨hc hh,fun heq => hn ?_⟩
    rw [← hw,← Set.mem_singleton_iff.mp heq]
    exact subset_span hh
  rw [← hw] at hqW
  have hne := hi.notMem_span h
  rw [Set.image_id] at hne
  have hpq : p + q ∈ span ℚ (B \ {b}) := add_mem hp (span_mono hc' hqW)
  rw [he] at hpq
  exact hne hpq

theorem free_exp_outside_core {V : Submodule ℚ ℂ} {B C : Set ℂ}
    (ha : ∀ a ∈ V, IsAlgebraic ℚ a)
    (hb : B ⊆ V) (hi : LinearIndepOn ℚ id B) (hc : C ⊆ B)
    (hw : span ℚ C = conjugateCore V) (s : ℂ) (hs : s ∈ exp '' B)
    (hn : s ∉ exp '' (conjugateCore V : Set ℂ)) :
    s ∉ graphClosure (((exp '' B) \ {s}) ∪ conj '' (exp '' B)) := by
  obtain ⟨b,h,rfl⟩ := hs
  have hnot : b ∉ conjugateCore V := fun h' => hn ⟨b,h',rfl⟩
  have hal : ∀ a ∈ (B \ {b}) ∪ conj '' B, IsAlgebraic ℚ a := by
    rintro a (ha'|⟨c,hc',rfl⟩)
    · exact ha a (hb ha'.1)
    · exact (ha c (hb hc')).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have hsub : ((exp '' B) \ {exp b}) ∪ conj '' (exp '' B) ⊆ exp '' ((B \ {b}) ∪ conj '' B) := by
    rintro _ (⟨⟨c,hc',rfl⟩,hn'⟩|⟨_,⟨c,hc',rfl⟩,rfl⟩)
    · exact ⟨c,.inl ⟨hc',fun e => hn' (congrArg exp (Set.mem_singleton_iff.mp e))⟩,rfl⟩
    · exact ⟨conj c,.inr ⟨c,hc',rfl⟩,exp_conj c⟩
  intro hh
  exact free_outside_core hb hi hc hw h hnot ((exp_mem_iff_span hal (ha b (hb h))).mp
    ((matroid ℚ ℂ).closure_subset_closure hsub hh))

end FormalDerivativeSchanuel.GraphHermitian
