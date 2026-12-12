import FormalDerivativeRiemann.DedekindPrimePowerMean

/-!
# 素理想与一次素理想的加权素数定理
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

private theorem sublinear_mean {f : ℕ → ℂ}
    (h : f =O[atTop] fun n => (n : ℝ)^(3/4 : ℝ)) :
    Tendsto (fun n : ℕ => f n / (n : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.bound
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/4) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hu := ht.const_mul C
  rw [mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hC, eventually_gt_atTop (0 : ℕ)] with n hn hp
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hp
  rw [norm_div, Complex.norm_natCast]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^(3/4 : ℝ))] at hn
  apply (div_le_iff₀ hn').mpr
  rw [mul_assoc, ← Real.rpow_add_one hn'.ne', show -(1/4 : ℝ)+1 = 3/4 by norm_num]
  exact hn

theorem thetaError_mean :
    Tendsto (fun n : ℕ => thetaError K n / (n : ℂ)) atTop (𝓝 0) := by
  have h := (primeError_mean K).sub (sublinear_mean (higherSum_isBigO K (by norm_num)))
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [primeError_split, add_div, add_sub_cancel_right]

theorem degreeOneError_mean :
    Tendsto (fun n : ℕ => degreeOneError K n / (n : ℂ)) atTop (𝓝 0) := by
  have h := (thetaError_mean K).sub (sublinear_mean (higherDegreeMass_isBigO K (by norm_num)))
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [thetaError_degrees, add_div, add_sub_cancel_right]

theorem splitTheta_mean :
    Tendsto (fun n : ℕ => splitTheta K n / (n : ℝ)) atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => (degreeOneError K n / (n : ℂ)).re) atTop (𝓝 (0 : ℂ).re) :=
    (continuous_re.tendsto (0 : ℂ)).comp (degreeOneError_mean K)
  have h := hr.add_const 1
  rw [zero_re, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [degreeOneError_real, ← ofReal_natCast, ← ofReal_div, ofReal_re, sub_div,
    div_self hn', sub_add_cancel]

end FormalDerivativeRiemann.Dedekind
