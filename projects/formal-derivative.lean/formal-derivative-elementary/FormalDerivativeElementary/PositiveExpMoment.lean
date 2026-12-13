module

public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic

public section

/-! Nonnegative moments turn summability of the integrated Taylor coefficients into integrability at the new exponent. -/
namespace FormalDerivativeElementary

open MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem exp_integrable_of_moment_sum {c h : ℝ} (hX : ∀ᵐ w ∂μ, 0 ≤ X w) (hh : 0 ≤ h)
    (hc : c ∈ interior (integrableExpSet X μ))
    (hs : Summable (fun n : ℕ => h^n / (n.factorial:ℝ) *
      (∫ w, X w ^ n * Real.exp (c * X w) ∂μ))) :
    Integrable (fun w => Real.exp ((c+h) * X w)) μ := by
  let F (n : ℕ) (w : Ω) := h^n / (n.factorial:ℝ) * (X w ^ n * Real.exp (c * X w))
  have hi (n : ℕ) : Integrable (F n) μ :=
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hc n).const_mul _
  have hp (n : ℕ) : 0 ≤ᵐ[μ] F n := by
    filter_upwards [hX] with w hw
    change 0 ≤ h^n / (n.factorial:ℝ) * (X w ^ n * Real.exp (c * X w))
    positivity
  have hn : Summable (fun n => ∫ w, ‖F n w‖ ∂μ) := by
    refine hs.congr fun n => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hp n] with w hw using (Real.norm_of_nonneg hw).symm
  have he (w : Ω) : (∑' n, F n w) = Real.exp ((c+h)*X w) := by
    rw [add_mul,Real.exp_add,mul_comm]
    have ht : HasSum (fun n : ℕ => (h * X w)^n / (n.factorial:ℝ)) (Real.exp (h*X w)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    refine (tsum_congr ?_).trans (ht.mul_right (Real.exp (c*X w))).tsum_eq
    intro n
    unfold F
    rw [mul_pow]
    ring
  have hv := hasSum_integral_of_summable_integral_norm hi hn
  simp_rw [he] at hv
  by_contra hbad
  rw [integral_undef hbad] at hv
  have hzero : ∫ w, F 0 w ∂μ = 0 := le_antisymm
    (hv.summable.le_tsum 0 (fun n _ => integral_nonneg_of_ae (hp n)) |>.trans_eq hv.tsum_eq)
    (integral_nonneg_of_ae (hp 0))
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hp 0) (hi 0)).mp hzero
  apply hbad
  refine (integrable_zero Ω ℝ μ).congr ?_
  filter_upwards [hz] with w hw
  simp [F,(Real.exp_pos _).ne'] at hw

end FormalDerivativeElementary
