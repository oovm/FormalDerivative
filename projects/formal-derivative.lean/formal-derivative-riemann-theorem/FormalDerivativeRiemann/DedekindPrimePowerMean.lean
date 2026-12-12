import FormalDerivativeRiemann.DedekindRegularZeta
import Mathlib.NumberTheory.LSeries.WienerIkehara

/-!
# 任意数域的素理想幂定理：按范数汇总的形式对数导数具有均值 1
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem normMangoldt_real (n : ℕ) : (‖normMangoldt K n‖ : ℂ) = normMangoldt K n := by
  let X := {x : PowerIndex K // powerNorm K x = n}
  let _ : Finite X := powerNorm_finite K n
  let _ := Fintype.ofFinite X
  let w (x : X) := Real.log (Ideal.absNorm x.val.1.val)
  have he : normMangoldt K n = ((∑ x : X, w x : ℝ) : ℂ) := by
    change (∑' x : X, Complex.log (Ideal.absNorm x.val.1.val)) = _
    rw [tsum_fintype, Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold w
    rw [ofReal_log (Nat.cast_nonneg _), ofReal_natCast]
  have hp : 0 ≤ ∑ x : X, w x := sum_nonneg fun x _ =>
    Real.log_nonneg (by exact_mod_cast (prime_norm_gt_one K x.val.1).le)
  rw [he, Complex.norm_real, Real.norm_of_nonneg hp]

theorem normMangoldt_range_le (N : ℕ) :
    (∑ i ∈ range N, ‖normMangoldt K i‖) ≤
      (Module.finrank ℚ K : ℝ) * (Real.log 4 + 4) * N := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Chebyshev.sum_range_vonMangoldt_le N)
    (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => normMangoldt_le_vonMangoldt K i

theorem primePower_mean :
    Tendsto (fun x : ℝ => (∑ n ∈ Icc 0 ⌊x⌋₊, ‖normMangoldt K n‖) / x) atTop (𝓝 1) := by
  refine WienerIkehara.tendsto_sum_div (G := primeBoundary K)
    (f := fun n => ‖normMangoldt K n‖) (normMangoldt_range_le K)
    (primeBoundary_analytic K).continuousOn ?_ (fun n => norm_nonneg _)
  intro s hs
  rw [primeBoundary_series K hs]
  have he : (fun n => (‖normMangoldt K n‖ : ℂ)) = (normMangoldt K : ℕ → ℂ) :=
    funext (normMangoldt_real K)
  simp only [he, ofReal_one]

theorem primeError_mean :
    Tendsto (fun n : ℕ => primeError K n / (n : ℂ)) atTop (𝓝 0) := by
  have h := ((primePower_mean K).comp tendsto_natCast_atTop_atTop).ofReal.sub_const 1
  rw [ofReal_one, sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, Nat.floor_natCast, ofReal_div, ofReal_sum, ofReal_natCast,
    normMangoldt_real, primeError_eq, sub_div, div_self (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  rw [show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _,
    ← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le n)]
  simp

end FormalDerivativeRiemann.Dedekind
