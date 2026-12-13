import FormalDerivativeSchanuel.GraphEnergySupport
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic

/-! Recover a full extra coordinate over the chosen number field.
The conjugate values used to test independence need not be in the
target field, and the embedding of the number field need not be real. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type} {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem rank_gain_of_escape {b : ι → ℂ} {z : ℂ} (hb : AlgebraicIndependent ℚ b)
    (hz : z ∉ graphClosure (Set.range b)) {L : IntermediateField K ℂ}
    (hL : ∀ i, b i ∈ L) (hzL : z ∈ L) :
    Cardinal.mk ι + 1 ≤ Algebra.trdeg K L := by
  have h : AlgebraicIndependent ℚ (fun i : Option ι => i.elim z b) :=
    option_iff.mpr ⟨hb,fun ht => hz (mem_graphClosure.mpr ht)⟩
  let y : Option ι → L := fun i => i.elim ⟨z,hzL⟩ (fun j => ⟨b j,hL j⟩)
  have hy : AlgebraicIndependent K y := by
    apply AlgebraicIndependent.of_comp L.val
    have he : L.val ∘ y = fun i : Option ι => i.elim z b := by
      funext i
      cases i <;> rfl
    rw [he]
    exact h.extendScalars K
  simpa only [Cardinal.mk_option] using hy.cardinalMk_le_trdeg

theorem energy_rank_gain {κ : Type*} [Fintype κ] {b : ι → ℂ} {x : κ → ℂ} {w v : ℂ}
    (hb : AlgebraicIndependent ℚ b)
    (hi : (matroid ℚ ℂ).Indep (Set.range b ∪ conj '' Set.range b))
    (hnew : ∃ i, x i ∉ graphClosure (Set.range b ∩ conj '' Set.range b))
    (hw : w ∈ graphClosure (Set.range b ∪ Set.range x))
    (hv : v ∈ graphClosure (Set.range b ∪ Set.range x))
    (he : ∑ i, x i * conj (x i) = w + conj v)
    {L : IntermediateField K ℂ} (hL : ∀ i, b i ∈ L) (hxL : ∀ i, x i ∈ L) :
    Cardinal.mk ι + 1 ≤ Algebra.trdeg K L := by
  by_cases h : ∀ i, x i ∈ graphClosure (Set.range b)
  · have hsub : Set.range b ∪ Set.range x ⊆ graphClosure (Set.range b) := by
      refine Set.union_subset ((matroid ℚ ℂ).subset_closure _) ?_
      rintro _ ⟨i,rfl⟩
      exact h i
    have hc := (matroid ℚ ℂ).closure_subset_closure hsub
    unfold graphClosure at hc
    rw [Matroid.closure_closure] at hc
    obtain ⟨i,hi'⟩ := hnew
    exact (hi' (energy_over_common hi h (hc hw) (hc hv) he i)).elim
  push Not at h
  obtain ⟨i,hi'⟩ := h
  exact rank_gain_of_escape hb hi' hL (hxL i)

end FormalDerivativeSchanuel.GraphHermitian
