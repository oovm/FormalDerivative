import FormalDerivativeRiemann.DedekindPeriod
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! A complete set of trace readings identifies an additive coset: the
annihilator of the trace partner is the original fractional ideal. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

private theorem phase_difference_integral {s t : ℝ} (h : tracePhase s = tracePhase t) :
    ∃ n : ℤ, s - t = (n : ℝ) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hi := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, mul_zero,
    zero_add, add_zero, mul_one, sub_zero] at hi
  norm_num at hi
  refine ⟨-n, ?_⟩
  rw [Int.cast_neg]
  apply mul_left_cancel₀ Real.pi_ne_zero
  linarith only [hi]

theorem trace_phase_coset_iff (x z : mixedSpace K) :
    (∀ y : idealLattice K (tracePartner I),
      tracePhase (traceReadout y.val x) = tracePhase (traceReadout y.val z)) ↔
      x - z ∈ idealLattice K I := by
  constructor
  · intro h
    have hf : integralFrequency (tracePartner I) (x - z) := by
      intro y hy
      rw [map_sub]
      exact phase_difference_integral (h ⟨y, hy⟩)
    simpa only [tracePartner_twice] using (integralFrequency_iff (tracePartner I)).mp hf
  · intro hz y
    simpa only [sub_add_cancel] using dual_phase_translate I y ⟨x - z, hz⟩ z

abbrev IdealTorus := mixedSpace K ⧸ (idealLattice K I).toAddSubgroup

theorem idealTorus_compact : CompactSpace (IdealTorus I) := by
  let q : mixedSpace K → IdealTorus I := QuotientAddGroup.mk
  have hc : Continuous q := (QuotientAddGroup.isQuotientMap_mk _).continuous
  have hp : ∀ z w, w ∈ idealLattice K I → q (z + w) = q z := by
    intro z w hw
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [add_sub_cancel_left]
    exact hw
  have hr := IsZLattice.isCompact_range_of_periodic (idealLattice K I) q hc hp
  rw [Set.range_eq_univ.mpr (show Function.Surjective q from QuotientAddGroup.mk_surjective)] at hr
  exact ⟨hr⟩

noncomputable def torusLift (f : mixedSpace K → ℂ) (hc : Continuous f)
    (hp : ∀ x z, x - z ∈ idealLattice K I → f x = f z) : C(IdealTorus I, ℂ) where
  toFun := Quotient.lift f (fun x z h =>
    hp x z (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound h :
      (QuotientAddGroup.mk x : IdealTorus I) = QuotientAddGroup.mk z)))
  continuous_toFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hc

noncomputable def traceCharacter (y : idealLattice K (tracePartner I)) :
    C(IdealTorus I, ℂ) :=
  torusLift I (fun x => tracePhase (traceReadout y.val x))
    (by
      have hc : Continuous tracePhase := by unfold tracePhase; fun_prop
      exact hc.comp (traceReadout y.val).continuous_of_finiteDimensional)
    (fun x z hx => (trace_phase_coset_iff I x z).mpr hx y)

@[simp] theorem traceCharacter_mk (y : idealLattice K (tracePartner I)) (x : mixedSpace K) :
    traceCharacter I y (QuotientAddGroup.mk x) = tracePhase (traceReadout y.val x) := rfl

theorem traceCharacter_separates {p q : IdealTorus I} (hpq : p ≠ q) :
    ∃ y : idealLattice K (tracePartner I), traceCharacter I y p ≠ traceCharacter I y q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
  by_contra! h
  exact hpq (QuotientAddGroup.eq_iff_sub_mem.mpr ((trace_phase_coset_iff I x z).mp h))

end FormalDerivativeRiemann.Dedekind
