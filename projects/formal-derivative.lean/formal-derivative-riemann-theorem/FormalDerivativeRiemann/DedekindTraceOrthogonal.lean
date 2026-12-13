import FormalDerivativeRiemann.DedekindPeriod

/-! Moving the cell by a half period reverses a nonconstant trace phase.
The integral is unchanged because the period lattice is fixed. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary MeasureTheory
open scoped Classical nonZeroDivisors Pointwise Real
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

theorem trace_half_shift (y : idealLattice K (tracePartner I)) (hy : y ≠ 0) :
    ∃ v : mixedSpace K, tracePhase (traceReadout y.val v) = -1 := by
  have hn : ∃ w, traceReadout y.val w ≠ 0 := by
    by_contra! he
    apply hy
    apply Subtype.ext
    change y.val = 0
    apply traceReadout_separates I
    intro i
    rw [map_zero, traceReadout_comm, he]
  obtain ⟨w, hw⟩ := hn
  refine ⟨((-1/2 : ℝ) / traceReadout y.val w) • w, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, tracePhase,
    show -2 * π * (-1 / 2) = π by ring]
  exact Complex.exp_pi_mul_I

theorem dual_phase_integral_zero (y : idealLattice K (tracePartner I)) (hy : y ≠ 0)
    {s : Set (mixedSpace K)} (hs : IsAddFundamentalDomain (idealLattice K I) s) :
    (∫ x in s, tracePhase (traceReadout y.val x)) = 0 := by
  have : VAddInvariantMeasure (idealLattice K I) (mixedSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (idealLattice K I).toAddSubgroup (mixedSpace K) volume)
  have : VAddCommClass (mixedSpace K) (idealLattice K I) (mixedSpace K) :=
    ⟨fun w u x => add_left_comm w u.val x⟩
  obtain ⟨v, hv⟩ := trace_half_shift I y hy
  let f := fun x => tracePhase (traceReadout y.val x)
  have he (x : mixedSpace K) : f (v + x) = -f x := by
    simp only [f, map_add, tracePhase_add, hv, neg_one_mul]
  have hi : (∫ x in s, f x) = -(∫ x in s, f x) := by
    calc
      _ = ∫ x in v +ᵥ s, f x :=
        hs.setIntegral_eq (hs.vadd_of_comm v) (f := f) (dual_phase_translate I y)
      _ = ∫ x in s, f (v + x) :=
        (measurePreserving_add_left volume v).setIntegral_image_emb
          (measurableEmbedding_const_vadd v) _ _
      _ = _ := by simp_rw [he, integral_neg]
  have hzero : (2 : ℂ) * (∫ x in s, f x) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hi
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

theorem dual_phase_orthogonal (y z : idealLattice K (tracePartner I))
    {s : Set (mixedSpace K)} (hs : IsAddFundamentalDomain (idealLattice K I) s) :
    (∫ x in s, tracePhase (traceReadout y.val x) * tracePhase (-traceReadout z.val x)) =
      if y = z then (ZLattice.covolume (idealLattice K I) : ℂ) else 0 := by
  have he (x : mixedSpace K) :
      tracePhase (traceReadout y.val x) * tracePhase (-traceReadout z.val x) =
        tracePhase (traceReadout (y - z).val x) := by
    rw [← tracePhase_add, traceReadout_comm x (y - z).val, Submodule.coe_sub, map_sub,
      traceReadout_comm y.val x, traceReadout_comm z.val x, sub_eq_add_neg]
  simp_rw [he]
  split
  · next hy =>
      subst z
      rw [sub_self, ZLattice.covolume_eq_measure_fundamentalDomain _ _ hs]
      have hzero (x : mixedSpace K) : traceReadout (0 : mixedSpace K) x = 0 := by
        rw [traceReadout_comm, map_zero]
      simp [hzero, tracePhase]
  · next hy => exact dual_phase_integral_zero I _ (sub_ne_zero.mpr hy) hs

end FormalDerivativeRiemann.Dedekind
