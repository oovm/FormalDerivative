import FormalDerivativeSchanuel.FieldTrdeg

/-!
# A conjugate pair as a witness for a prescribed direction

If a transcendental x and its conjugate are dependent, but y and its
conjugate are independent, then x and y are independent.  The automorphism
need not have finite order.  No assumption about an exponential map is used.
-/

namespace FormalDerivativeSchanuel.ConjugatePair

universe u

variable {K C : Type u} [Field K] [Field C] [Algebra K C]

private theorem pair_iff {x y : C} :
    AlgebraicIndependent K ![x, y] ↔
      Transcendental K x ∧ Transcendental (Algebra.adjoin K ({x} : Set C)) y := by
  have hc : ({1} : Set (Fin 2))ᶜ = {0} := by
    ext i
    exact (by decide : ∀ j : Fin 2, j ∈ ({1} : Set (Fin 2))ᶜ ↔ j ∈ ({0} : Set (Fin 2))) i
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (1 : Fin 2), hc, Set.image_singleton]
  refine and_congr ?_ Iff.rfl
  let _ : Subsingleton {j : Fin 2 // j ≠ 1} :=
    ⟨fun i j => Subtype.ext ((by decide : ∀ a b : Fin 2, a ≠ 1 → b ≠ 1 → a = b)
      i.val j.val i.property j.property)⟩
  exact algebraicIndependent_singleton_iff (R := K)
    (x := fun j : {j : Fin 2 // j ≠ 1} => ![x, y] j.val) ⟨0, by decide⟩

private theorem dependent_over {x y : C} (hx : Transcendental K x)
    (h : ¬ AlgebraicIndependent K ![x, y]) :
    IsAlgebraic (Algebra.adjoin K ({x} : Set C)) y := by
  by_contra hy
  exact h (pair_iff.mpr ⟨hx, hy⟩)

private theorem via_singleton {x y z : C}
    (hy : IsAlgebraic (Algebra.adjoin K ({x} : Set C)) y)
    (hz : IsAlgebraic (Algebra.adjoin K ({y} : Set C)) z) :
    IsAlgebraic (Algebra.adjoin K ({x} : Set C)) z := by
  refine hz.adjoin_of_forall_isAlgebraic ?_
  rintro a ⟨ha, _⟩
  rw [Set.mem_singleton_iff] at ha
  exact ha.symm ▸ hy

/-- Allow the map on the ambient field to move the coefficient field.
It suffices that both embeddings agree on coefficients. -/
theorem independent_of_semilinear (τ : K →+* K) (σ : C →+* C)
    (hcomm : (algebraMap K C).comp τ = σ.comp (algebraMap K C)) {x y : C}
    (hx : Transcendental K x) (hσx : Transcendental K (σ x))
    (hxx : ¬ AlgebraicIndependent K ![x, σ x])
    (hyy : AlgebraicIndependent K ![y, σ y]) :
    AlgebraicIndependent K ![x, y] := by
  by_contra hxy
  have hy := (pair_iff.mp hyy).1
  have hyx : ¬ AlgebraicIndependent K ![y, x] := by
    intro h
    apply hxy
    have he : ![y, x] ∘ (Equiv.swap (0 : Fin 2) 1) = ![x, y] := by
      funext i
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl <;> simp
    rw [← he]
    exact h.comp _ (Equiv.swap _ _).injective
  have hσxy : ¬ AlgebraicIndependent K ![σ x, σ y] := by
    intro h
    apply hxy
    refine AlgebraicIndependent.of_ringHom_of_comp_eq (f := τ) (g := σ) ?_ τ.injective hcomm
    have he : σ ∘ ![x, y] = ![σ x, σ y] := by
      funext i
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl <;> rfl
    rwa [he]
  exact (pair_iff.mp hyy).2 (via_singleton (dependent_over hy hyx)
    (via_singleton (dependent_over hx hxx) (dependent_over hσx hσxy)))

/-- The special case in which the coefficients are fixed pointwise. -/
theorem independent_of_conjugate (σ : C ≃ₐ[K] C) {x y : C}
    (hx : Transcendental K x)
    (hxx : ¬ AlgebraicIndependent K ![x, σ x])
    (hyy : AlgebraicIndependent K ![y, σ y]) :
    AlgebraicIndependent K ![x, y] := by
  refine independent_of_semilinear (RingHom.id K) σ.toRingEquiv.toRingHom ?_ hx ?_ hxx hyy
  · exact RingHom.ext fun a => (σ.commutes a).symm
  · intro h
    exact hx ((isAlgebraic_algHom_iff σ.toAlgHom σ.injective).mp h)

/-- The two witnesses can be any coordinates of the actual target field. -/
theorem two_le_trdeg_of_conjugate (σ : C ≃ₐ[K] C) {x y : C} {S : Set C}
    (hxS : x ∈ S) (hyS : y ∈ S) (hx : Transcendental K x)
    (hxx : ¬ AlgebraicIndependent K ![x, σ x])
    (hyy : AlgebraicIndependent K ![y, σ y]) :
    (2 : Cardinal) ≤ Algebra.trdeg K ↥(IntermediateField.adjoin K S) := by
  have hind := independent_of_conjugate σ hx hxx hyy
  have hsub : Set.range ![x, y] ⊆ S := by
    rintro _ ⟨i, rfl⟩
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
    · exact hxS
    · exact hyS
  simpa using le_trdeg_adjoin_of_subset hsub (fin_card_le_trdeg_adjoin_range hind)

end FormalDerivativeSchanuel.ConjugatePair
