import FormalDerivativeRiemann.DedekindFrobWindowPoly

/-! Compare one polynomial with every moving cutoff on a linear range of centers and radii. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal
universe u
variable {L : Type u} [Field L] [NumberField L]

theorem placeWindowPoly_moving_error {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ᶠ T : ℝ in atTop, ∀ (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (Y R : ℝ),
      (v:ℝ) = c*T → Y ∈ Set.Icc (T/2) (3*T/2) → R ∈ Set.Icc (r*T) (T/4) →
      |(∑ p ∈ logBandPrimes Y R, movingPlaceTerm g v b Y p) -
        (placeWindowPoly g v b c T).eval Y| ≤ 2 * Real.exp (-T) := by
  obtain ⟨c₀,hc₀,hcut⟩ := movingPlace_uniform_cut.{u} hr hb
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hcc
  filter_upwards [hcut,eventually_ge_atTop b,eventually_ge_atTop (1/c)] with T ht hTb hTc
  intro g v Y R hv hy hR
  have hT := hb.trans hTb
  have hv₁ : 1 ≤ (v:ℝ) := by rw [hv,mul_comm]; exact (div_le_iff₀ hc).mp hTc
  have hv₂ : (v:ℝ) ≤ c₀*T := hv.trans_le (mul_le_mul_of_nonneg_right hcc hT)
  have hu : |T-Y| ≤ T := abs_le.mpr ⟨by linarith only [hy.2,hT],by linarith only [hy.1,hT]⟩
  have h := ht L g v (T-Y) R hv₁ hv₂ hu hR.1
  rw [sub_sub_cancel,cutPlaceTerm_finite] at h
  have hsub : logBandPrimes Y R ⊆ logBandPrimes T T := by
    intro p hp
    obtain ⟨hp',hm⟩ := mem_logBandPrimes.mp hp
    exact mem_logBandPrimes.mpr ⟨hp',abs_le.mpr
      ⟨by linarith only [(abs_le.mp hm).1,hy.1,hR.2,hT],
       by linarith only [(abs_le.mp hm).2,hy.2,hR.2,hT]⟩⟩
  let f := movingPlaceTerm g v b Y
  have hpos := movingPlaceTerm_nonneg g v hb Y
  have hlow : ∑ p ∈ logBandPrimes Y R, f p ≤ ∑ p ∈ logBandPrimes T T, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hpos p)
  have hupp : ∑ p ∈ logBandPrimes T T, f p ≤ ∑' p, f p :=
    (movingPlaceTerm_summable g hv₁ hb Y).sum_le_tsum _ (fun p _ => hpos p)
  rw [two_mul,← Real.norm_eq_abs]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ p ∈ logBandPrimes T T, f p) _).trans
    (add_le_add ?_ ?_)
  · rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hlow)]
    exact (sub_le_sub hupp le_rfl).trans h.2
  · rw [Real.norm_eq_abs]
    exact (placeWindowPoly_fixed_error g hc hb hTb hv₁ hv
      ⟨by linarith only [hy.1,hT],by linarith only [hy.2,hT]⟩).trans
        (Real.exp_le_exp.mpr (by linarith only [hT]))

end FormalDerivativeRiemann.Dedekind
