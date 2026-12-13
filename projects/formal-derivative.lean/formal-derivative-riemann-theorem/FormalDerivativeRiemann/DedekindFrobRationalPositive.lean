import FormalDerivativeRiemann.DedekindFrobPermutationPositive
import FormalDerivativeRiemann.RationalContinuation

/-! Rational zeta has no real shifted pole other than zero; every right zero forces a positive interval. -/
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

theorem rational_shifted_pole_nonreal (w : ℂ) (hw : w ∈ shiftedZetaPoles ℚ)
    (hn : w ≠ 0) : w.im ≠ 0 := by
  intro hi
  have he : ((w.re+1 : ℝ):ℂ) = w+1 := by
    rw [ofReal_add,ofReal_one]
    exact congrArg (· + 1) (Complex.ext rfl (by simp [hi]) : (w.re:ℂ) = w)
  have h := rational_regular_nonzero (show 0 < w.re+1 by linarith only [hw.1])
  rw [he,(regularZeta_near ℚ (s := w+1) (by simpa using hn)).eq_of_nhds,
    hw.2.resolve_left hn,mul_zero] at h
  exact h rfl

theorem rational_positive_interval (θ : 𝓞 ℚ) (he : 0 < θ.exponent) {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b) {z : ℂ}
    (hz : z ∈ shiftedZetaPoles ℚ) (hn : z ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ L η k : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < k ∧
      ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ≥0) (u : ℝ), (v:ℝ) = c*T → -T+L ≤ u → u ≤ T/2 →
      ∃ t : ℝ, 0 ≤ t ∧ t+η ≤ L ∧
        ∀ h ∈ Set.Icc (0:ℝ) η, ∀ R : ℝ, r*T ≤ R →
          k * Real.exp (c*T*(z.re^2-z.im^2)/2 + z.re*(T-u)) ≤
            (permutationWindow (minpoly ℚ (θ:ℚ)) v b (T-u+(t+h)) R - b) :=
  permutation_positive_interval θ he hr hb rational_shifted_pole_nonreal hz hn

end FormalDerivativeRiemann.Dedekind
