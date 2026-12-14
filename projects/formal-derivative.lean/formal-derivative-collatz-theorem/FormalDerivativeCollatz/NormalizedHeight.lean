import FormalDerivativeCollatz.OddVisitSeries

/-! 同一原轨道除以输入偏导后的高度。加一的贡献是偏导倒数的三分之一，
也可按相对修正因子 1 + 1/(3xᵢ) 逐步累乘。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

noncomputable def prefixSlope (a : ℕ → ℕ) (r : ℕ) : ℝ :=
  (3 : ℝ) ^ r / 2 ^ (∑ i ∈ range r, a i)

theorem prefixSlope_pos (a : ℕ → ℕ) (r : ℕ) : 0 < prefixSlope a r := by
  unfold prefixSlope
  positivity

theorem prefixSlope_succ (a : ℕ → ℕ) (r : ℕ) :
    prefixSlope a (r+1) = prefixSlope a r * 3 / 2 ^ a r := by
  unfold prefixSlope
  rw [sum_range_succ,pow_add,pow_succ]
  ring

variable {x a : ℕ → ℕ}

theorem normalized_step (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (r : ℕ) :
    (x (r+1) : ℝ) / prefixSlope a (r+1) =
      (x r : ℝ) / prefixSlope a r + (prefixSlope a r)⁻¹ / 3 := by
  have h' : (2:ℝ) ^ a r * x (r+1) = 3 * (x r : ℝ) + 1 := by exact_mod_cast h r
  rw [prefixSlope_succ]
  have hp := prefixSlope_pos a r
  field_simp
  linarith

theorem normalized_prefix (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (r : ℕ) :
    (x r : ℝ) / prefixSlope a r =
      x 0 + (∑ i ∈ range r, (prefixSlope a i)⁻¹) / 3 := by
  induction r with
  | zero => simp [prefixSlope]
  | succ r ih =>
    rw [normalized_step h r,ih,sum_range_succ]
    ring

theorem normalized_upper (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (r : ℕ) :
    (x r : ℝ) / prefixSlope a r ≤
      x 0 * Real.exp ((∑ i ∈ range r, (x i : ℝ)⁻¹) / 3) := by
  induction r with
  | zero => simp [prefixSlope]
  | succ r ih =>
    have hx : 0 < (x r : ℝ) := by
      have := Nat.odd_iff.mp (ho r)
      exact_mod_cast (show 0 < x r by omega)
    have hp := prefixSlope_pos a r
    rw [normalized_step h r,sum_range_succ,add_div,Real.exp_add,← mul_assoc]
    calc
      _ = (x r : ℝ) / prefixSlope a r * ((x r : ℝ)⁻¹ / 3 + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul ih (Real.add_one_le_exp _) (by positivity) (by positivity)

end FormalDerivativeCollatz
