import FormalDerivativeElementary.MixedGaussian
import FormalDerivativeElementary.TorusPeriodization

/-! Integral coordinates on a fractional ideal and its trace partner. -/
namespace FormalDerivativeElementary
open MeasureTheory NumberField NumberField.mixedEmbedding Module UnitAddTorus
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
local notation "D" => Free.ChooseBasisIndex ℤ I
local notation "b" => fractionalIdealLatticeBasis K I

noncomputable def latticePoint (n : D → ℤ) : mixedSpace K :=
  (b).equivFun.symm (fun i => (n i : ℝ))

theorem latticePoint_mem (n : D → ℤ) : latticePoint I n ∈ idealLattice K I := by
  rw [← span_idealLatticeBasis, Basis.mem_span_iff_repr_mem]
  intro i
  refine ⟨n i, ?_⟩
  change algebraMap ℤ ℝ (n i) = (b).equivFun ((b).equivFun.symm _) i
  rw [LinearEquiv.apply_symm_apply]
  simp

noncomputable def latticePointEquiv : (D → ℤ) ≃ idealLattice K I :=
  Equiv.ofBijective (fun n => ⟨latticePoint I n, latticePoint_mem I n⟩) (by
    constructor
    · intro m n h
      have he := congrArg Subtype.val h
      have hh := (b).equivFun.symm.injective (show latticePoint I m = latticePoint I n from he)
      funext i
      exact Int.cast_injective (α := ℝ) (congrFun hh i)
    · rintro ⟨x,hx⟩
      rw [← span_idealLatticeBasis, Basis.mem_span_iff_repr_mem] at hx
      choose n hn using hx
      refine ⟨n, Subtype.ext ?_⟩
      change (b).equivFun.symm (fun i => (n i : ℝ)) = x
      apply (b).equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext i
      simpa [Basis.equivFun_apply] using hn i)

noncomputable def tracePoint (m : D → ℤ) : mixedSpace K :=
  ∑ i, m i • mixedEmbedding K ((basisOfFractionalIdeal K I).traceDual i)

theorem tracePoint_pair (m : D → ℤ) (x : mixedSpace K) :
    traceReadout (tracePoint I m) x = ∑ i, (m i : ℝ) * (b).equivFun x i := by
  rw [traceReadout_comm, tracePoint, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, traceReadout_comm, traceReadout_coord, zsmul_eq_mul]
  rfl

theorem tracePoint_basis (m : D → ℤ) (i : D) :
    traceReadout (b i) (tracePoint I m) = m i := by
  rw [traceReadout_comm, tracePoint_pair]
  simp only [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply]
  simp

theorem tracePoint_mem (m : D → ℤ) : tracePoint I m ∈ idealLattice K (tracePartner I) := by
  rw [← integralFrequency_iff]
  intro x hx
  obtain ⟨n,h⟩ := (latticePointEquiv I).surjective ⟨x,hx⟩
  have he : latticePoint I n = x := congrArg Subtype.val h
  refine ⟨∑ i, m i * n i, ?_⟩
  rw [← he, traceReadout_comm, tracePoint_pair, latticePoint, LinearEquiv.apply_symm_apply]
  simp

noncomputable def tracePointEquiv : (D → ℤ) ≃ idealLattice K (tracePartner I) :=
  Equiv.ofBijective (fun m => ⟨tracePoint I m, tracePoint_mem I m⟩) (by
    constructor
    · intro m n h
      have he : tracePoint I m = tracePoint I n := congrArg Subtype.val h
      funext i
      exact Int.cast_injective (α := ℝ) (by rw [← tracePoint_basis I m i, he, tracePoint_basis])
    · rintro ⟨y,hy⟩
      have h := (integralFrequency_iff I).mpr hy
      have hb (i : D) : b i ∈ idealLattice K I := by
        rw [← span_idealLatticeBasis]
        exact Submodule.subset_span (Set.mem_range_self _)
      choose m hm using fun i => h _ (hb i)
      refine ⟨m, Subtype.ext (traceReadout_separates I ?_)⟩
      intro i
      exact (tracePoint_basis I m i).trans (hm i).symm)

theorem tracePoint_phase (m : D → ℤ) (x : D → ℝ) :
    mFourier (-m) (Torus.project x) =
      tracePhase (traceReadout (tracePoint I m) ((b).equivFun.symm x)) := by
  rw [tracePoint_pair, LinearEquiv.apply_symm_apply, tracePhase_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  change fourier (-(m i)) (x i : UnitAddCircle) = _
  rw [fourier_coe_apply, tracePhase]
  congr 1
  push_cast
  ring

end FormalDerivativeElementary
