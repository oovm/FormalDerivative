import FormalDerivativeRiemann.MoebiusFiniteWindow

/-!
# 用同一反演的余数和控制平衡修正项
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


noncomputable def muHarmonic (L : ℕ) : ℂ := ∑ d ∈ Icc 1 L, gridMu d / (d : ℂ)

theorem gridCorrection_harmonic (N : ℕ) :
    gridCorrection N = (N+1 : ℂ) * muHarmonic (N+1) := by
  rw [gridCorrection, muHarmonic, ← grid_sum_shift]
  simp only [recipScale, ofReal_inv, ofReal_natCast, div_eq_mul_inv]

theorem gridMu_floor_sum {n : ℕ} (h : 1 ≤ n) :
    (∑ d ∈ Icc 1 n, gridMu d * ((n/d : ℕ) : ℂ)) = 1 := by
  rw [← grid_sum_shift]
  exact gridMu_exact h le_rfl

theorem gridCorrection_mod (N : ℕ) :
    gridCorrection N = 1 +
      ∑ d ∈ Icc 1 (N+1), gridMu d * (((N+1)%d : ℕ) : ℂ) / (d : ℂ) := by
  rw [gridCorrection_harmonic, muHarmonic, mul_sum]
  have he := gridMu_floor_sum (n := N+1) (by omega)
  conv_rhs => lhs; rw [← he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hd).1; omega)
  have hm : (d : ℂ) * (((N+1)/d : ℕ) : ℂ) + (((N+1)%d : ℕ) : ℂ) = N+1 := by
    exact_mod_cast Nat.div_add_mod (N+1) d
  field_simp
  linear_combination -gridMu d * hm

theorem gridCorrection_linear (N : ℕ) : ‖gridCorrection N‖ ≤ (N : ℝ)+1 := by
  rw [gridCorrection_mod]
  have ht (d : ℕ) (hd : d ∈ Icc 1 (N+1)) :
      ‖gridMu d * (((N+1)%d : ℕ) : ℂ) / (d : ℂ)‖ ≤ if d = 1 then (0:ℝ) else 1 := by
    split
    · subst d; rw [Nat.mod_one]; simp
    have hd' : 0 < d := (mem_Icc.mp hd).1
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    apply (div_le_one (by positivity)).mpr
    exact (mul_le_of_le_one_left (by positivity) (norm_gridMu_le_one d)).trans
      (by exact_mod_cast (Nat.mod_lt (N+1) hd').le)
  refine (norm_add_le _ _).trans ((add_le_add (le_of_eq norm_one) ((norm_sum_le _ _).trans
    (sum_le_sum ht))).trans ?_)
  have he (d : ℕ) : (if d = 1 then (0:ℝ) else 1) = 1 - if d = 1 then 1 else 0 := by
    split <;> simp
  simp_rw [he]
  rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (by simp), sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp <;> linarith

end FormalDerivativeRiemann.ClassicalZeta
