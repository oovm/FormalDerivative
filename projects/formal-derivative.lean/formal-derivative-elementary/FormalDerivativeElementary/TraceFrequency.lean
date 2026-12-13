import FormalDerivativeElementary.MixedTracePairing

/-! Recover every integral frequency, including the reverse inclusion in the mixed space. -/
namespace FormalDerivativeElementary

open NumberField NumberField.mixedEmbedding Module Finset
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

theorem traceReadout_comm (x y : mixedSpace K) : traceReadout y x = traceReadout x y :=
  congrArg mixedTrace (mul_comm x y)

theorem traceReadout_coord (i : Free.ChooseBasisIndex ℤ I) :
    traceReadout (mixedEmbedding K ((basisOfFractionalIdeal K I).traceDual i)) =
      (fractionalIdealLatticeBasis K I).coord i := by
  apply (fractionalIdealLatticeBasis K I).ext
  intro j
  rw [fractionalIdealLatticeBasis_apply, traceReadout_embedding,
    Module.Basis.trace_mul_traceDual, ← fractionalIdealLatticeBasis_apply]
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split <;> simp_all

theorem traceReadout_separates {x y : mixedSpace K}
    (h : ∀ i, traceReadout (fractionalIdealLatticeBasis K I i) x =
      traceReadout (fractionalIdealLatticeBasis K I i) y) : x = y := by
  have he : traceReadout x = traceReadout y := by
    apply (fractionalIdealLatticeBasis K I).ext
    intro i
    rw [traceReadout_comm, h i, traceReadout_comm]
  apply (fractionalIdealLatticeBasis K I).repr.injective
  ext i
  change (fractionalIdealLatticeBasis K I).coord i x = (fractionalIdealLatticeBasis K I).coord i y
  rw [← traceReadout_coord, traceReadout_comm, he, traceReadout_comm]

def integralFrequency (z : mixedSpace K) : Prop :=
  ∀ y ∈ idealLattice K I, ∃ n : ℤ, traceReadout y z = (n : ℝ)

theorem integralFrequency_lift {z : mixedSpace K} (h : integralFrequency I z) :
    ∃ x : K, mixedEmbedding K x = z := by
  let b := basisOfFractionalIdeal K I
  have hb (i : Free.ChooseBasisIndex ℤ I) :
      fractionalIdealLatticeBasis K I i ∈ idealLattice K I := by
    rw [mem_idealLattice, fractionalIdealLatticeBasis_apply]
    exact ⟨_, (mem_span_basisOfFractionalIdeal K).mp
      (Submodule.subset_span (Set.mem_range_self i)), rfl⟩
  choose n hn using fun i => h _ (hb i)
  refine ⟨∑ i, n i • b.traceDual i, traceReadout_separates I ?_⟩
  intro j
  rw [hn, map_sum, map_sum]
  have he (i : Free.ChooseBasisIndex ℤ I) :
      traceReadout (fractionalIdealLatticeBasis K I j) (mixedEmbedding K (n i • b.traceDual i)) =
        if j = i then (n i : ℝ) else 0 := by
    rw [map_zsmul, map_zsmul, fractionalIdealLatticeBasis_apply, traceReadout_embedding]
    unfold b
    rw [Module.Basis.trace_traceDual_mul]
    split <;> simp
  simp_rw [he]
  simp

theorem integralFrequency_iff {z : mixedSpace K} :
    integralFrequency I z ↔ z ∈ idealLattice K (tracePartner I) := by
  rw [mem_idealLattice]
  constructor
  · intro hz
    obtain ⟨x,rfl⟩ := integralFrequency_lift I hz
    refine ⟨x,(mem_tracePartner I x).mpr ?_,rfl⟩
    intro y hy
    obtain ⟨n,hn⟩ := hz _ ((mem_idealLattice K I).mpr ⟨y,hy,rfl⟩)
    rw [traceReadout_embedding] at hn
    refine ⟨n,?_⟩
    exact_mod_cast hn.symm
  · rintro ⟨x,hx,rfl⟩ y hy
    obtain ⟨a,ha,rfl⟩ := (mem_idealLattice K I).mp hy
    obtain ⟨n,hn⟩ := (mem_tracePartner I x).mp hx a ha
    refine ⟨n,?_⟩
    rw [traceReadout_embedding, ← hn]
    simp

end FormalDerivativeElementary
