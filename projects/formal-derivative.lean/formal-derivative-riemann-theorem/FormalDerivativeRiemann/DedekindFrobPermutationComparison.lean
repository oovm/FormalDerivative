import FormalDerivativeRiemann.DedekindFrobPermutationLine

/-! All automorphisms share one variance coefficient, height, scale and dilation in the finite comparison. -/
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

noncomputable def permutationMass (P : ℚ[X]) : ℝ :=
  ∑ g : P.Gal, (permutationMultiplicity P g : ℝ)

theorem permutation_finite_comparison (θ : 𝓞 K) (he : 0 < θ.exponent) {r b σ : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hs : 0 < σ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ᶠ H : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      ∀ (v : ℝ≥0) (u R : ℝ), (v:ℝ) = c*T → |u| ≤ T → r*T ≤ R →
        ‖(permutationWindow (minpoly ℚ (θ:K)) v b (T-u) R : ℂ) -
          permutationLine θ v b σ (T-u) H‖ ≤
            permutationMass (minpoly ℚ (θ:K)) * (2 * Real.exp (-T)) := by
  let P := minpoly ℚ (θ:K)
  choose bound hbound h using fun g : P.Gal => movingPlace_finite_comparison g hr hb hs
  obtain ⟨g₀,_,hmin⟩ := univ.exists_min_image bound univ_nonempty
  refine ⟨bound g₀,hbound g₀,?_⟩
  intro c hc hcc
  have hall := Filter.eventually_all.mpr fun g : P.Gal =>
    h g c hc (hcc.trans (hmin g (mem_univ g)))
  filter_upwards [hall] with H hH
  filter_upwards [Filter.eventually_all.mpr hH] with T hT
  intro v u R hv hu hR
  rw [permutationWindow_eq,permutationLine_eq θ he v _ _ _ hs,
    ← Finset.sum_sub_distrib,permutationMass,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  simp only [← mul_sub,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hT g v u R hv hu hR) (Nat.cast_nonneg _)

end FormalDerivativeRiemann.Dedekind
