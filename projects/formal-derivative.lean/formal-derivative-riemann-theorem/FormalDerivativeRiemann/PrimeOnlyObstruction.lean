import FormalDerivativeRiemann.ClassicalRHExit

/-!
# 高次素幂不能掩盖离线零点引起的素数误差
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


theorem primePowerTail_bound {a : ℝ} (ha : 1 / 2 ≤ a) :
    (fun n : ℕ => Chebyshev.psi n - Chebyshev.theta n) =O[atTop] fun n => (n : ℝ)^a := by
  have h := Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.trans (IsBigO.of_bound' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha

theorem psi_error_of_theta {a : ℝ} (ha : 1 / 2 ≤ a)
    (h : (fun n : ℕ => Chebyshev.theta n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a) :
    (fun n : ℕ => Chebyshev.psi n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a := by
  refine ((primePowerTail_bound ha).add h).congr_left ?_
  intro n
  ring

theorem theta_error_not_isBigO_of_zero {ρ : ℂ} (hz : riemannZeta ρ = 0)
    {a : ℝ} (ha : 1 / 2 ≤ a) (hρ : a < ρ.re) :
    ¬ ((fun n : ℕ => Chebyshev.theta n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a) :=
  fun h => psi_error_not_isBigO_of_zero hz (by linarith : 0 ≤ a) hρ (psi_error_of_theta ha h)

theorem rh_of_theta_error
    (h : ∀ a : ℝ, 1 / 2 < a → a < 1 → (fun n : ℕ => Chebyshev.theta n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a) :
    RiemannHypothesis :=
  rh_of_psi_error (fun a ha hl => psi_error_of_theta ha.le (h a ha hl))

end FormalDerivativeRiemann.ClassicalZeta
