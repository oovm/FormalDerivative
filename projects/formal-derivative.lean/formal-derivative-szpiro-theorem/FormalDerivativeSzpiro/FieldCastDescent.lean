import FormalDerivativeSzpiro.FieldCastBudget
import FormalDerivativeSzpiro.EndpointUnbounded

/-! A bound over any one number field descends to the rational problem
at the same slope. No uniformity in the choice of the field is needed. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField
open scoped Classical

theorem cast_profile (K : Type*) [Field K] [NumberField K] (T : PrimitiveDifference)
    {L : ℝ} (hL : 6 ≤ L) :
    (Module.finrank ℚ K : ℝ) * T.excess L ≤ profileSum L (castRatio K T) := by
  obtain ⟨D⟩ := T.parts_exist
  have hc := cast_finite (K := K) (Int.natAbs_ne_zero.mpr T.hc)
  have hq := cast_finite (K := K) D.budget_pos.ne'
  have hf := cast_finite (K := K) D.conductor_pos.ne'
  have hm : Function.HasFiniteSupport
      (fun P : Place K => (L-6)*castTerm D.conductor P) :=
    hf.subset fun P h h0 => h (by simp [show castTerm _ P = 0 from h0])
  obtain ⟨hz,hz'⟩ := cast_ne K T
  have h : (∑ᶠ P : Place K, (castTerm T.C.natAbs P - castTerm D.budget P -
      (L-6)*castTerm D.conductor P)) ≤ profileSum L (castRatio K T) :=
    finsum_le_finsum (hc.sub hq |>.sub hm) (target_finite L hz hz')
      (fun P => cast_term_le P D hL)
  have hcq : Function.HasFiniteSupport
      (fun P : Place K => castTerm T.C.natAbs P - castTerm D.budget P) := hc.sub hq
  rw [finsum_sub_distrib hcq hm,finsum_sub_distrib hc hq,← mul_finsum,
    cast_sum K (Int.natAbs_ne_zero.mpr T.hc),cast_sum K D.budget_pos.ne',
    cast_sum K D.conductor_pos.ne'] at h
  rw [D.excess_eq]
  apply le_trans _ h
  exact le_of_eq (by ring)

theorem rational_of_field {K : Type*} [Field K] [NumberField K] {L : ℝ}
    (hL : 6 ≤ L) (h : CurveBound K L) :
    ∃ B : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], totalExcess L E ≤ B := by
  obtain ⟨B,hB⟩ := (field_norm_iff_profile K L hL).mp h
  apply (rational_tame_iff_integer L hL).mpr
  refine ⟨B / Module.finrank ℚ K,?_⟩
  intro T
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [le_div_iff₀ hd,mul_comm]
  exact (cast_profile K T hL).trans (hB _ (cast_ne K T).1 (cast_ne K T).2)

theorem no_field_six (K : Type*) [Field K] [NumberField K] : ¬ CurveBound K 6 :=
  fun h => Endpoint.no_uniform_six (rational_of_field le_rfl h)

theorem no_field_sixth_endpoint (K : Type*) [Field K] [NumberField K] :
    ¬ SixthBound K 6 := fun h => no_field_six K (curves_of_sixth le_rfl h)

end FormalDerivative.Szpiro.FieldProfile
