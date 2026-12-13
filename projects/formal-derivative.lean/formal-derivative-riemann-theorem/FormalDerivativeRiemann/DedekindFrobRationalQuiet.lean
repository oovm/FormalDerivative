import FormalDerivativeRiemann.DedekindFrobRationalPositive

/-! If the rational spectrum has only its main term, the same finite windows have an exponential gap below any prescribed right zero. -/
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

theorem rational_quiet_window (α : 𝓞 ℚ) (he : 0 < α.exponent)
    (hquiet : ∀ w ∈ shiftedZetaPoles ℚ, w = 0) {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b) {z : ℂ} (hlo : -(1/2) < z.re) (hx : z.re < 0) :
    ∃ δ c₀ : ℝ, 0 < δ ∧ 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (v : ℝ≥0) (u R : ℝ), (v:ℝ) = c*T → |u| ≤ T → u ≤ T/2 → r*T ≤ R →
        |permutationWindow (minpoly ℚ (α:ℚ)) v b (T-u) R - b| ≤
          D * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u) - δ*T) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hlo
  obtain ⟨δ,c₁,hδ,hc₁,hgap⟩ := gaussian_target_gap (t := z.im) hlo hx ha'
  obtain ⟨c₂,hc₂,hformula⟩ := permutation_explicit_formula α he hr hb zero_lt_one ha
    (ha'.trans hx) 0
  refine ⟨δ,min c₁ c₂,hδ,lt_min hc₁ hc₂,?_⟩
  intro c hc hcc
  obtain ⟨l,hl,H,hH,B,C,hB,hC,S,hS,hT⟩ := hformula c hc (le_min_iff.mp hcc).2
  have h0 : 0 ≤ H := (le_max_left _ _).trans hH.le
  have hsingle : S = {0} := by
    ext w
    rw [mem_singleton]
    constructor
    · exact fun hw => hquiet w ((hS w).mp hw).2
    rintro rfl
    exact (hS 0).mpr ⟨⟨⟨(hl.2.trans (ha'.trans hx)).le,zero_le_one⟩,
      ⟨neg_nonpos.mpr h0,h0⟩⟩,by norm_num,Or.inl rfl⟩
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  filter_upwards [hT] with T ht
  intro v u R hv hu hu' hR
  have h := hgap c hc (le_min_iff.mp hcc).1 l hl T u hu hu'
  have hq := ht v u R hv hu hR
  rw [hsingle,Finset.sum_singleton,permutationResidue,ite_eq_left rfl,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hq
  rw [add_mul]
  exact hq.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.1) hB)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.2) hC))

end FormalDerivativeRiemann.Dedekind
