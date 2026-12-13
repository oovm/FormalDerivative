import FormalDerivativeRiemann.DedekindFrobPermutationKernel
import FormalDerivativeElementary.LogIntervalAnalytic

/-! Regularity of the actual permutation kernel off the shifted pole and zeta zeros. -/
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

theorem permutationShift_analytic (θ : 𝓞 K) {s : ℂ} (hs : -(1/2) < s.re)
    (hn : s ≠ 0) (hz : continuedZeta K (s+1) ≠ 0) :
    AnalyticAt ℂ (permutationShift θ) s := by
  have hw : 1/2 < (s+1).re := by rw [add_re,one_re]; linarith
  have h₁ : s+1 ≠ 1 := by simpa using hn
  have ha := continuedZeta_analytic K (s+1) ⟨by linarith,h₁⟩
  have hd : AnalyticAt ℂ (logDeriv (continuedZeta K)) (s+1) :=
    ha.deriv.div ha hz
  have hc : AnalyticAt ℂ (permutationContinuation θ) (s+1) :=
    (hd.neg.sub (linearCorrection_analytic K hw)).add (permutationException_analytic θ _)
  exact hc.comp (f := fun z : ℂ => z+1) (analyticAt_id.add analyticAt_const)

theorem permutationMultiplier_analytic (v : ℝ≥0) (b Y : ℝ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (logIntervalFactor b z * Complex.exp ((v:ℂ)*z^2/2)) *
      Complex.exp (z*Y)) s := by
  have h : AnalyticAt ℂ (fun z : ℂ => (v:ℂ)*z^2/2) s :=
    (analyticAt_const.mul (analyticAt_id.pow 2)).div analyticAt_const (by norm_num)
  exact ((logIntervalFactor_analytic b s).mul h.cexp).mul
    (analyticAt_id.mul analyticAt_const).cexp

theorem permutationKernel_meromorphic (θ : 𝓞 K) (v : ℝ≥0) (b Y : ℝ)
    {s : ℂ} (hs : -(1/2) < s.re) :
    MeromorphicAt (permutationKernel θ v b Y) s := by
  have he : permutationKernel θ v b Y = fun z => permutationShift θ z *
      ((logIntervalFactor b z * Complex.exp ((v:ℂ)*z^2/2)) * Complex.exp (z*Y)) :=
    funext fun _ => mul_assoc _ _ _
  rw [he]
  exact (permutationShift_meromorphic θ hs).mul (permutationMultiplier_analytic v b Y s).meromorphicAt

theorem permutationKernel_analytic (θ : 𝓞 K) (v : ℝ≥0) (b Y : ℝ)
    {s : ℂ} (hs : -(1/2) < s.re) (hn : s ≠ 0) (hz : continuedZeta K (s+1) ≠ 0) :
    AnalyticAt ℂ (permutationKernel θ v b Y) s := by
  have he : permutationKernel θ v b Y = fun z => permutationShift θ z *
      ((logIntervalFactor b z * Complex.exp ((v:ℂ)*z^2/2)) * Complex.exp (z*Y)) :=
    funext fun _ => mul_assoc _ _ _
  rw [he]
  exact (permutationShift_analytic θ hs hn hz).mul (permutationMultiplier_analytic v b Y s)

end FormalDerivativeRiemann.Dedekind
