import FormalDerivativeRiemann.PrimeOnlyObstruction

/-!
# 把全局误差严格归约到单个对半区间
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


theorem dyadic_growth {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : (fun n : ℕ => f n - f (n/2)) =O[atTop] fun n => (n : ℝ)^a) :
    f =O[atTop] fun n => (n : ℝ)^a := by
  obtain ⟨C, hc, hh⟩ := h.exists_pos
  obtain ⟨N, hn⟩ := eventually_atTop.1 hh.bound
  let B := ∑ i ∈ range (N+1), ‖f i‖
  let r := (1/2 : ℝ)^a
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  let K := C / (1-r)
  have hk : 0 < K := div_pos hc (by linarith)
  have hK : C + K*r = K := by
    have h' : K * (1-r) = C := div_mul_cancel₀ _ (by linarith)
    linarith
  have hb : 0 ≤ B := sum_nonneg (fun _ _ => norm_nonneg _)
  have bound (n : ℕ) : ‖f n‖ ≤ B + K*(n : ℝ)^a := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases ht : n ≤ N
      · apply le_add_of_le_of_nonneg _ (by positivity)
        exact single_le_sum (f := fun i => ‖f i‖) (fun i _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le ht))
      have hs := hn n (by omega)
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)] at hs
      have hl : ((n/2 : ℕ) : ℝ)^a ≤ r * (n : ℝ)^a := by
        unfold r
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) (by positivity)]
        apply Real.rpow_le_rpow (by positivity) _ ha.le
        have hnat : 2 * (n/2) ≤ n := by omega
        have hc' : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnat
        linarith
      calc
        ‖f n‖ ≤ ‖f n - f (n/2)‖ + ‖f (n/2)‖ := norm_le_norm_sub_add _ _
        _ ≤ C * (n : ℝ)^a + (B + K * ((n/2 : ℕ) : ℝ)^a) := add_le_add hs (ih _ (by omega))
        _ ≤ C * (n : ℝ)^a + (B + K * (r * (n : ℝ)^a)) := by gcongr
        _ = B + K * (n : ℝ)^a := by linear_combination (n : ℝ)^a * hK
  refine IsBigO.of_bound (B + K) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn'
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a), add_mul]
  exact (bound n).trans (add_le_add_left (le_mul_of_one_le_right hb
    (Real.one_le_rpow (by exact_mod_cast hn') ha.le)) _)

noncomputable def intervalError (n : ℕ) : ℝ :=
  Chebyshev.theta n - Chebyshev.theta (n/2 : ℕ) - ((n : ℝ) - ((n/2 : ℕ) : ℝ))

theorem theta_error_of_interval {a : ℝ} (ha : 0 < a)
    (h : intervalError =O[atTop] fun n => (n : ℝ)^a) :
    (fun n : ℕ => Chebyshev.theta n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a := by
  apply dyadic_growth ha
  refine h.congr_left fun n => ?_
  unfold intervalError
  ring

theorem interval_error_exceeds_of_zero {ρ : ℂ} (hz : riemannZeta ρ = 0)
    {a : ℝ} (ha : 1 / 2 ≤ a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a < |intervalError n| := by
  by_contra! h
  apply theta_error_not_isBigO_of_zero hz ha hρ
  apply theta_error_of_interval (by linarith)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
  exact h n hn

theorem rh_of_interval_error
    (h : ∀ a : ℝ, 1 / 2 < a → a < 1 → intervalError =O[atTop] fun n => (n : ℝ)^a) :
    RiemannHypothesis :=
  rh_of_theta_error (fun a ha hl => theta_error_of_interval (by linarith) (h a ha hl))

end FormalDerivativeRiemann.ClassicalZeta
