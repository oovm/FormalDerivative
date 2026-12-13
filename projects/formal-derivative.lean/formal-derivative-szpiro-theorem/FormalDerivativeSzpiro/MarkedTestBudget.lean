import FormalDerivativeSzpiro.MarkedTestHeight

/-! Uniform cost of reading a coefficient table, independent of which
order survives. The number of inputs only enters logarithmically. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K] {d k T M : ℕ} {E C F : ℝ}

theorem row_test_budget {z : K} (hz : logHeight₁ z ≤ E) (hk : k ≤ d) :
    logHeight (rowTest d k z) ≤ d * (E + (totalWeight K : ℝ) * Real.log 2) := by
  have hpow := mul_le_mul (show ((d-k : ℕ) : ℝ) ≤ d by exact_mod_cast Nat.sub_le d k)
    hz (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hbin := Real.log_le_log (by exact_mod_cast Nat.choose_pos hk : (0:ℝ) < d.choose k)
    (show (d.choose k : ℝ) ≤ (2:ℝ)^d by exact_mod_cast Nat.choose_le_two_pow d k)
  rw [Real.log_pow] at hbin
  exact (row_test_height z hk).trans ((add_le_add hpow
    (mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg (totalWeight K)))).trans_eq (by ring))

theorem row_test_uniform {z : K} (hz : logHeight₁ z ≤ E) (hk : k ≤ d)
    (hd : (d:ℝ) ≤ C*T) (hM : 0 < M) (hF : Real.log M ≤ F*T) :
    logHeight (rowTest d k z) + (totalWeight K : ℝ) * Real.log (M * ((d:ℝ)+1)) ≤
      T * (C * (E + (totalWeight K : ℝ) * Real.log 2) + totalWeight K * (F+C)) := by
  have hE := (zero_le_logHeight₁ z).trans hz
  have hlog := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d+1)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₁ := (row_test_budget hz hk).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  rw [Real.log_mul (by positivity : (M:ℝ) ≠ 0) (by positivity)]
  have h₂ : Real.log M + Real.log ((d:ℝ)+1) ≤ F*T + C*T := by linarith only [hlog,hF,hd]
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (totalWeight K)))).trans_eq
    (by ring)

end FormalDerivative.Szpiro.FieldProfile.Line
