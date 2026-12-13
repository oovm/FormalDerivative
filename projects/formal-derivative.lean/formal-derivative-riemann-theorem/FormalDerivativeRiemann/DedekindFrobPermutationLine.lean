import FormalDerivativeRiemann.DedekindFrobPermutationRectangle

/-! The same fixed-root character acts on the finite rational prime window and the finite vertical integral. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal Real

noncomputable def permutationLine (θ : 𝓞 K) (v : ℝ≥0) (b σ Y H : ℝ) : ℂ :=
  ((2*π : ℝ)⁻¹ : ℝ) • ∫ t in Set.Icc (-H) H, permutationKernel θ v b Y (verticalPoint σ t)

theorem permutationLine_eq (θ : 𝓞 K) (he : 0 < θ.exponent) (v : ℝ≥0)
    (b Y H : ℝ) {σ : ℝ} (hs : 0 < σ) :
    permutationLine θ v b σ Y H =
      ∑ g : (minpoly ℚ (θ:K)).Gal, (permutationMultiplicity (minpoly ℚ (θ:K)) g : ℂ) *
        placeFiniteLine g v b σ Y H := by
  let P := minpoly ℚ (θ:K)
  have hi (g : P.Gal) (_ : g ∈ (univ : Finset P.Gal)) :
      IntegrableOn (fun t => (permutationMultiplicity P g : ℂ) * placeVertical g v b σ Y t)
        (Set.Icc (-H) H) := by
    have hz : Continuous (verticalPoint σ) := by unfold verticalPoint; fun_prop
    have hc : Continuous (placeVertical g v b σ Y) :=
      ((placeLaplace_line_continuous g hs).mul (windowVertical_continuous v b hs)).mul
        (by fun_prop)
    exact (continuous_const.mul hc).continuousOn.integrableOn_compact isCompact_Icc
  unfold permutationLine
  simp_rw [permutationKernel_line θ he v b Y hs]
  rw [integral_finsetSum _ hi, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [integral_const_mul,placeFiniteLine,Complex.real_smul]
  exact mul_left_comm _ _ _

noncomputable def permutationWindow (P : ℚ[X]) (v : ℝ≥0) (b Y R : ℝ) : ℝ :=
  ∑ p ∈ logBandPrimes Y R, permutationWeight P p * normalWindow v b (Real.log p - Y)

theorem permutationWindow_eq (P : ℚ[X]) (v : ℝ≥0) (b Y R : ℝ) :
    (permutationWindow P v b Y R : ℂ) =
      ∑ g : P.Gal, (permutationMultiplicity P g : ℂ) *
        ((∑ p ∈ logBandPrimes Y R, movingPlaceTerm g v b Y p : ℝ) : ℂ) := by
  unfold permutationWindow
  simp only [permutationWeight,Finset.sum_mul,movingPlaceTerm,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end FormalDerivativeRiemann.Dedekind
