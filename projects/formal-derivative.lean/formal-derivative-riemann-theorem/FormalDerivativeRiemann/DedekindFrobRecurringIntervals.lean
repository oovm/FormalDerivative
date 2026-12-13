import FormalDerivativeRiemann.DedekindFrobIntervalFamily

/-! A fixed element recurs along any prescribed divergent scale sequence. -/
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

/-- Fix the field and polynomial before choosing the sequence of scales.
The same automorphism then works on a cofinal subsequence. -/
def recurringPlaceIntervals (P : ℚ[X]) (z : ℂ) : Prop :=
  ∀ r ∈ Set.Ioc (0:ℝ) (1/4), ∀ b : ℝ, 0 < b →
    ∀ κ ∈ Set.Ioc (0:ℝ) (1/2), ∀ β ∈ Set.Ioo (-z.re) (1/2),
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ w C : ℝ, 0 < w ∧ 0 < C ∧
    ∀ T : ℕ → ℝ, Tendsto T atTop atTop → ∃ g : P.Gal,
      ∃ᶠ n in atTop, ∀ v : ℝ≥0, (v:ℝ) = c*T n →
        placeIntervalFamily P g v (T n) κ r b β w C

theorem recurringPlaceIntervals_of_run (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {z : ℂ} (hx : z.re ≤ 0)
    (h : ∀ r ∈ Set.Ioc (0:ℝ) (1/4), ∀ b : ℝ, 0 < b → positiveChannelRun K z r b) :
    recurringPlaceIntervals (minpoly ℚ (θ:K)) z := by
  intro r hr b hb κ hκ β hβ
  obtain ⟨c₀,hc₀,hc⟩ := placeIntervalFamily_of_run θ he hd hr hb hκ hx hβ.1 hβ.2
    (h r hr b hb)
  refine ⟨c₀,hc₀,?_⟩
  intro c hc' hcc
  obtain ⟨w,C,hw,hC,hlarge⟩ := hc c hc' hcc
  refine ⟨w,C,hw,hC,?_⟩
  intro T hT
  apply Filter.frequently_exists.mp
  apply Filter.Eventually.frequently
  filter_upwards [hT.eventually hlarge,hT.eventually (eventually_ge_atTop 0)] with n hn hpos
  have hv := Real.coe_toNNReal _ (mul_nonneg hc'.le hpos)
  obtain ⟨g,hg⟩ := hn _ hv
  refine ⟨g,?_⟩
  intro v hv'
  have : v = (c*T n).toNNReal := NNReal.eq (hv'.trans hv.symm)
  exact this.symm ▸ hg

end FormalDerivativeRiemann.Dedekind
