import FormalDerivativeRiemann.DedekindFormalLog

/-!
# 素理想幂的三点正性与边界零点约束
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal

theorem primePowerTerm_shift (σ : ℝ) (z : ℂ) (x : PowerIndex K) :
    primePowerTerm K (σ + z) x.1 x.2 =
      primePowerTerm K σ x.1 x.2 * idealTerm K z (x.1.val ^ (x.2+1)) := by
  have hn := Nat.ne_of_gt (lt_trans Nat.zero_lt_one (powerNorm_gt_one K x))
  unfold powerNorm at hn
  simp only [primePowerTerm, ← idealTerm_pow]
  simp only [idealTerm, LSeries.term_of_ne_zero hn, cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
    div_eq_mul_inv, mul_inv]
  ring

theorem primePowerTerm_three_point (σ : ℝ) {z : ℂ} (hz : z.re = 0) (x : PowerIndex K) :
    0 ≤ 3 * (primePowerTerm K σ x.1 x.2).re +
      4 * (primePowerTerm K (σ+z) x.1 x.2).re +
      (primePowerTerm K (σ+(z+z)) x.1 x.2).re := by
  let w := idealTerm K z (x.1.val ^ (x.2+1))
  have hn := Nat.ne_of_gt (lt_trans Nat.zero_lt_one (powerNorm_gt_one K x))
  unfold powerNorm at hn
  have hw : ‖w‖ = 1 := by
    simp only [w, idealTerm, LSeries.norm_term_eq, ite_eq_right hn, hz, Real.rpow_zero,
      norm_one, div_one]
  have hw' : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  have h2 : idealTerm K (z+z) (x.1.val ^ (x.2+1)) = w*w := by
    simp only [w, idealTerm, LSeries.term_of_ne_zero hn, cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
      div_mul_div_comm, one_mul]
  have hr := primePowerTerm_norm K σ x.1 x.2
  rw [ofReal_re] at hr
  rw [primePowerTerm_shift, primePowerTerm_shift, h2, ← hr]
  change 0 ≤ 3 * _ + 4 * ((_ : ℂ) * w).re + _
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hpos := mul_nonneg (norm_nonneg (primePowerTerm K σ x.1 x.2)) (sq_nonneg (1 + w.re))
  linear_combination 2 * hpos + ‖primePowerTerm K σ x.1 x.2‖ * hw'

theorem neg_logDeriv_three_point {σ : ℝ} (hs : 1 < σ) {z : ℂ} (hz : z.re = 0) :
    0 ≤ 3 * (-logDeriv (dedekindZeta K) σ).re +
      4 * (-logDeriv (dedekindZeta K) (σ+z)).re +
      (-logDeriv (dedekindZeta K) (σ+(z+z))).re := by
  have h₀ := (Complex.hasSum_re (primePower_hasSum K (s := σ) hs)).mul_left 3
  have h₁ := (Complex.hasSum_re (primePower_hasSum K (s := σ+z) (by simpa [hz]))).mul_left 4
  have h₂ := Complex.hasSum_re (primePower_hasSum K (s := σ+(z+z)) (by simpa [hz]))
  rw [← ((h₀.add h₁).add h₂).tsum_eq]
  exact tsum_nonneg (primePowerTerm_three_point K σ hz)

end FormalDerivativeRiemann.Dedekind
