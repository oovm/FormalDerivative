import FormalDerivativeRiemann.DedekindFrobPermutationShift

/-! Identify the weighted vertical integrand and its nonvanishing signed residues after Gaussian smoothing. -/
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

noncomputable def permutationKernel (θ : 𝓞 K) (v : ℝ≥0) (b Y : ℝ) (s : ℂ) : ℂ :=
  permutationShift θ s * (logIntervalFactor b s * Complex.exp ((v:ℂ)*s^2/2)) *
    Complex.exp (s * Y)

theorem permutationKernel_line (θ : 𝓞 K) (he : 0 < θ.exponent) (v : ℝ≥0)
    (b Y : ℝ) {σ : ℝ} (hs : 0 < σ) (t : ℝ) :
    permutationKernel θ v b Y (verticalPoint σ t) =
      ∑ g : (minpoly ℚ (θ:K)).Gal, (permutationMultiplicity (minpoly ℚ (θ:K)) g : ℂ) *
        placeVertical g v b σ Y t := by
  have ht : 0 < (verticalPoint σ t).re := by simpa using hs
  rw [permutationKernel,permutationShift,← permutationLaplace_eq θ he ht,
    permutationLaplace,Finset.sum_mul,Finset.sum_mul]
  exact sum_congr rfl fun g _ => by simp only [placeVertical,windowVertical,mul_assoc]

theorem permutationKernel_limit (θ : 𝓞 K) (v : ℝ≥0) (b Y : ℝ) {x a : ℂ}
    (h : Tendsto (fun s => (s-x)*permutationShift θ s) (𝓝[≠] x) (𝓝 a)) :
    Tendsto (fun s => (s-x)*permutationKernel θ v b Y s) (𝓝[≠] x)
      (𝓝 (a * logIntervalFactor b x * Complex.exp (x*Y + (v:ℂ)*x^2/2))) := by
  have hc : Continuous (logIntervalFactor b) := by
    unfold logIntervalFactor
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (s : ℂ) (t : ℝ) => Complex.exp (-s*t)) (by unfold Function.uncurry; fun_prop) _ _
  have h₁ := hc.continuousAt (x := x) |>.continuousWithinAt (s := {x}ᶜ) |>.tendsto
  have h₂ : ContinuousAt (fun s : ℂ => Complex.exp (s*Y + (v:ℂ)*s^2/2)) x := by fun_prop
  refine ((h.mul h₁).mul h₂.continuousWithinAt.tendsto).congr' (Eventually.of_forall fun s => ?_)
  change ((s-x)*permutationShift θ s * logIntervalFactor b s) *
    Complex.exp (s*Y + (v:ℂ)*s^2/2) = (s-x)*permutationKernel θ v b Y s
  rw [permutationKernel,Complex.exp_add]
  ring

theorem permutationKernel_main (θ : 𝓞 K) (v : ℝ≥0) (b Y : ℝ) :
    Tendsto (fun s => s*permutationKernel θ v b Y s) (𝓝[≠] (0:ℂ)) (𝓝 (b:ℂ)) := by
  have h := permutationKernel_limit θ v b Y (x := 0) (a := 1)
    (by simpa only [sub_zero] using permutationShift_main θ)
  simpa [logIntervalFactor_zero] using h

theorem permutationKernel_zero (θ : 𝓞 K) (v : ℝ≥0) {b : ℝ} (hb : 0 < b) (Y : ℝ)
    {ρ : ℂ} (hp : 1/2 < ρ.re) (hlt : ρ.re < 1) (hz : continuedZeta K ρ = 0) :
    ∃ m : ℤ, 0 < m ∧ meromorphicOrderAt (continuedZeta K) ρ = m ∧
      let x := ρ-1
      let a := -(m:ℂ) * logIntervalFactor b x * Complex.exp (x*Y + (v:ℂ)*x^2/2)
      a ≠ 0 ∧ Tendsto (fun s => (s-x)*permutationKernel θ v b Y s) (𝓝[≠] x) (𝓝 a) := by
  obtain ⟨m,hm,ho,h⟩ := permutationShift_zero θ hp hlt hz
  have hn : (ρ-1).re < 0 := by rw [sub_re,one_re]; linarith
  exact ⟨m,hm,ho,mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hm.ne'))
    (logIntervalFactor_ne_zero hb hn)) (Complex.exp_ne_zero _),permutationKernel_limit θ v b Y h⟩

end FormalDerivativeRiemann.Dedekind
