import FormalDerivativeRiemann.ImmediateTailObstruction

/-!
# 保留同一组反演权重，把远尾推到四次尺度
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


theorem norm_gridMu_le_one (d : ℕ) : ‖gridMu d‖ ≤ 1 := by
  unfold gridMu
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

theorem gridCorrection_bound (N : ℕ) : ‖gridCorrection N‖ ≤ ((N : ℝ)+1)^2 := by
  have h (i : Fin (N+1)) :
      ‖gridMu (gridDivisor i) * (recipScale gridDivisor i : ℂ)‖ ≤ 1 := by
    have ht := recipScale_bounds gridDivisor_pos i
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans (norm_gridMu_le_one _)
  rw [gridCorrection, norm_mul, ← Nat.cast_one (R := ℂ), ← Nat.cast_add,
    Complex.norm_natCast, Nat.cast_add, Nat.cast_one, sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq (by simp))

theorem balancedMu_mass_upper (N : ℕ) :
    1 + (∑ i, ‖balancedMu N i‖) ≤ 3 * ((N : ℝ)+1)^2 := by
  have h (i : Fin (N+1)) : ‖balancedMu N i‖ ≤
      1 + if i = Fin.last N then ((N : ℝ)+1)^2 else 0 := by
    unfold balancedMu
    refine (norm_sub_le _ _).trans (add_le_add (norm_gridMu_le_one _) ?_)
    split
    · exact gridCorrection_bound N
    · simp
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at ht
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

def farCutoff (N : ℕ) : ℕ := (N+1)^4 - 1

theorem balancedMu_far_tail_upper {a : ℝ} (ha : 0 < a) (N : ℕ) :
    gridTailBound a (balancedMu N) (farCutoff N) ≤
      (3/a) * ((N : ℝ)+1) ^ (-(4*a-2)) := by
  have hc : ((farCutoff N : ℝ)+1) = ((N : ℝ)+1)^4 := by
    have hh : farCutoff N + 1 = (N+1)^4 := Nat.sub_add_cancel (show 1 ≤ (N+1)^4 from Nat.one_le_iff_ne_zero.mpr (by positivity))
    exact_mod_cast hh
  have hp : 0 < (N : ℝ)+1 := by positivity
  rw [gridTailBound, hc]
  refine (mul_le_mul_of_nonneg_left (balancedMu_mass_upper N)
    (by positivity : 0 ≤ (((N : ℝ)+1)^4)^(-a) / a)).trans_eq ?_
  rw [show -(4*a-2) = ((4 : ℕ) : ℝ)*(-a) + ((2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add hp, Real.rpow_natCast_mul hp.le, Real.rpow_natCast]
  ring

theorem balancedMu_far_tail_tends_to_zero {a : ℝ} (ha : 1/2 < a) :
    Tendsto (fun N => gridTailBound a (balancedMu N) (farCutoff N)) atTop (𝓝 0) := by
  have h0 : 0 < a := by linarith
  have hc : Tendsto (fun N : ℕ => (N : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hl := (tendsto_rpow_neg_atTop (by linarith : 0 < 4*a-2)).comp hc
  have ht : Tendsto (fun N : ℕ => 3/a * ((N : ℝ)+1)^(-(4*a-2))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hl.const_mul (3/a)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun N => by unfold gridTailBound; positivity) (balancedMu_far_tail_upper h0)

end FormalDerivativeRiemann.ClassicalZeta
