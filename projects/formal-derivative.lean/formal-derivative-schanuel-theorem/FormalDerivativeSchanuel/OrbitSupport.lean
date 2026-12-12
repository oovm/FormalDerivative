import FormalDerivativeSchanuel.FieldTrdeg

/-!
# Common support of conjugate coordinate sets

The conjugate sets may overlap. Only their union must be independent.
The base-field embeddings can move the coefficients.
-/

namespace FormalDerivativeSchanuel.OrbitSupport

open AlgebraicIndependent

universe u v
variable {K C : Type u} [Field K] [Field C] [Algebra K C]
variable {ι : Type v} [Nonempty ι] {S : Set C} {b : C}

private theorem map_relation (τ : K →+* K) (σ : C →+* C)
    (hcomm : (algebraMap K C).comp τ = σ.comp (algebraMap K C))
    (hi : AlgebraicIndepOn K id (σ '' S))
    (h : IsAlgebraic (Algebra.adjoin K S) b) :
    IsAlgebraic (Algebra.adjoin K (σ '' S)) (σ b) := by
  by_contra ht
  let f : S → C := Subtype.val
  let g : S → C := σ ∘ f
  have hr : Set.range g = σ '' S := by
    rw [show g = σ ∘ (Subtype.val : S → C) from rfl, Set.range_comp, Subtype.range_coe]
  have hg : AlgebraicIndependent K g := by
    let j : S → ↥(σ '' S) := fun a => ⟨g a, a.val, a.property, rfl⟩
    have hj : Function.Injective j := fun a c he =>
      Subtype.ext (σ.injective (congrArg Subtype.val he))
    exact (show AlgebraicIndependent K (Subtype.val : ↥(σ '' S) → C) from hi).comp j hj
  have hm : AlgebraicIndependent K (σ ∘ fun o : Option S => o.elim b f) := by
    have hh : AlgebraicIndependent K (fun o : Option S => o.elim (σ b) g) :=
      option_iff.mpr ⟨hg, by rwa [hr]⟩
    convert hh using 1
    funext o
    cases o <;> rfl
  have h0 := AlgebraicIndependent.of_ringHom_of_comp_eq τ σ hm τ.injective hcomm
  have hh := (option_iff.mp h0).2
  change Transcendental (Algebra.adjoin K (Set.range (Subtype.val : S → C))) b at hh
  rw [Subtype.range_coe] at hh
  exact hh h

/-- A relation for the anchor descends to the common coordinates. The anchor
may move, provided that it is algebraic over each of its images. -/
theorem algebraic_over_common (τ : ι → K →+* K) (σ : ι → C →+* C)
    (hcomm : ∀ i, (algebraMap K C).comp (τ i) = (σ i).comp (algebraMap K C))
    (hb : ∀ i, IsAlgebraic (Algebra.adjoin K ({σ i b} : Set C)) b)
    (hi : AlgebraicIndepOn K id (⋃ i, σ i '' S))
    (h : IsAlgebraic (Algebra.adjoin K S) b) :
    IsAlgebraic (Algebra.adjoin K (⋂ i, σ i '' S)) b := by
  have hc : b ∈ (matroid K C).closure (⋂ i, σ i '' S) := by
    rw [Matroid.closure_iInter_eq_iInter_closure_of_iUnion_indep _
      (matroid_indep_iff.mpr hi)]
    refine Set.mem_iInter.mpr fun i => ?_
    rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    refine (hb i).adjoin_of_forall_isAlgebraic ?_
    rintro a ⟨ha, _⟩
    rw [Set.mem_singleton_iff] at ha
    rw [ha]
    exact map_relation (τ i) (σ i) (hcomm i)
      (hi.mono (Set.subset_iUnion (fun j => σ j '' S) i)) h
  rwa [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at hc

/-- Empty common support rules out every relation with a transcendental anchor. -/
theorem independent_of_empty_common (τ : ι → K →+* K) (σ : ι → C →+* C)
    (hcomm : ∀ i, (algebraMap K C).comp (τ i) = (σ i).comp (algebraMap K C))
    (hb : ∀ i, IsAlgebraic (Algebra.adjoin K ({σ i b} : Set C)) b)
    (hi : AlgebraicIndepOn K id (⋃ i, σ i '' S))
    (hempty : (⋂ i, σ i '' S) = ∅) (ht : Transcendental K b)
    (hs : S ⊆ ⋃ i, σ i '' S) :
    AlgebraicIndependent K (fun o : Option S => o.elim b Subtype.val) := by
  refine option_iff.mpr ⟨hi.mono hs, ?_⟩
  rw [Subtype.range_coe]
  intro h
  have ha := algebraic_over_common τ σ hcomm hb hi h
  rw [hempty] at ha
  have hsingle : (matroid K C).Indep {b} := by
    rw [matroid_indep_iff]
    exact (algebraicIndependent_singleton_iff (R := K)
      (x := (Subtype.val : ↥({b} : Set C) → C)) ⟨b, rfl⟩).mpr ht
  have hn := hsingle.notMem_closure_sdiff_of_mem (Set.mem_singleton b)
  rw [Set.sdiff_self, matroid_closure_eq, SetLike.mem_coe,
    Subalgebra.mem_algebraicClosure] at hn
  exact hn ha

/-- The bound is in the original field, even if the other images are outside it. -/
theorem trdeg_of_empty_common (τ : ι → K →+* K) (σ : ι → C →+* C)
    (hcomm : ∀ i, (algebraMap K C).comp (τ i) = (σ i).comp (algebraMap K C))
    (hb : ∀ i, IsAlgebraic (Algebra.adjoin K ({σ i b} : Set C)) b)
    (hi : AlgebraicIndepOn K id (⋃ i, σ i '' S))
    (hempty : (⋂ i, σ i '' S) = ∅) (ht : Transcendental K b)
    (hs : S ⊆ ⋃ i, σ i '' S) {L : IntermediateField K C}
    (hx : b ∈ L) (hy : ∀ y ∈ S, y ∈ L) :
    Cardinal.mk S + 1 ≤ Algebra.trdeg K L := by
  let g : Option S → L := fun o => o.elim ⟨b, hx⟩ (fun y => ⟨y.val, hy y.val y.property⟩)
  have he : L.val ∘ g = fun o : Option S => o.elim b Subtype.val := by
    funext o
    cases o <;> rfl
  have hg : AlgebraicIndependent K g := by
    apply AlgebraicIndependent.of_comp L.val
    rw [he]
    exact independent_of_empty_common τ σ hcomm hb hi hempty ht hs
  simpa only [Cardinal.mk_option] using hg.cardinalMk_le_trdeg

end FormalDerivativeSchanuel.OrbitSupport
