module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

/-! Control polynomially many endpoint tests by the same exponent that pays the discount. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A single lower bound on the base handles both the sample weight
and the number of tests. The exponent J is fixed before choosing the base. -/
theorem power_test_and_weight {B m n : ℝ} {J : ℕ}
    (hJ : 101 ≤ J) (hb : 1000*((J:ℝ)+1) ≤ B) (hm : m = B^J)
    (hn' : n ≤ B) :
    B^101 ≤ m ∧ Real.log (m^2 * B^101) ≤ B^94 ∧
    8 * m^4 * n * m^3 + 1 < Real.exp (m*B * (B/(4*m))) := by
  have hj : (101:ℝ) ≤ J := by exact_mod_cast hJ
  have hp : 32 ≤ B := by linarith
  have bp : 0 < B := by linarith
  have hone : 1 ≤ B := by linarith
  have hb' : B^101 ≤ m := by rw [hm]; exact pow_le_pow_right₀ hone hJ
  have hbm : B ≤ m := le_trans (by
    simpa using pow_le_pow_right₀ hone (show 1 ≤ (101:ℕ) by decide)) hb'
  have mp : 0 < m := bp.trans_le hbm
  have hlog : Real.log m = (J:ℝ)*Real.log B := by rw [hm,Real.log_pow]
  have hlin : Real.log B ≤ B := (Real.log_le_sub_one_of_pos bp).trans (by linarith)
  have hjb := mul_le_mul_of_nonneg_right hb bp.le
  refine ⟨hb',?_,?_⟩
  · rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,hlog]
    push_cast
    have hhigh : B^2 ≤ B^94 := pow_le_pow_right₀ hone (by decide)
    linarith only [hhigh,hjb,mul_nonneg (Nat.cast_nonneg (α := ℝ) J) bp.le,mul_le_mul_of_nonneg_left hlin
      (by positivity : 0 ≤ 2*(J:ℝ)+101),bp.le]
  · have ht : 8*m^4*n*m^3+1 ≤ m^9 := by
      have hm1 := hone.trans hbm
      have hh : 1 ≤ m^8 := one_le_pow₀ hm1
      have h₁ := mul_le_mul_of_nonneg_left (hn'.trans hbm) (by positivity : 0 ≤ 8*m^7)
      have h₂ := mul_le_mul_of_nonneg_right (show (9:ℝ) ≤ m by linarith) (by positivity : 0 ≤ m^8)
      linarith only [hh,h₁,h₂]
    refine ht.trans_lt ((Real.log_lt_iff_lt_exp (by positivity : 0 < m^9)).mp ?_)
    rw [Real.log_pow,hlog,show m*B*(B/(4*m)) = B^2/4 by field_simp]
    push_cast
    linarith only [hjb,bp,mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg (α := ℝ) J),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) J) bp.le]

end FormalDerivativeElementary
