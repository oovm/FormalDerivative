import FormalDerivativeSzpiro.MarkedPointScale

/-! At the explicit scale the logarithmic input aspect and even one
extra tag coordinate fit within the number of available targets. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line

theorem point_power_dimension {S : ℝ} {u r M B n : ℕ} (hS : 1 ≤ S)
    (hu : 0 < u) (hr : r ≤ 2*u) (hM : 0 < M) (hB : 0 < B)
    (ha : Real.log M ≤ (u:ℝ) + Real.log B)
    (hn : Real.exp (1000 * u * S^200) ≤ n) :
    M * pointRatio S ^ r < n * B := by
  have hs : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hn' : (0:ℝ) < n := (Real.exp_pos _).trans_le hn
  have hN : 1000 * (u:ℝ) * S^200 ≤ Real.log n := (Real.le_log_iff_exp_le hn').mpr hn
  have hr' : (r:ℝ) ≤ 2*u := by exact_mod_cast hr
  have hp : 0 < (pointRatio S : ℝ) := by unfold pointRatio; positivity
  have he : (r:ℝ) * Real.log (pointRatio S) ≤ 2*u * (5*S^5) :=
    (mul_le_mul_of_nonneg_left (point_power_ratio hS) (Nat.cast_nonneg r)).trans
      (mul_le_mul_of_nonneg_right hr' (by positivity))
  have h5 : (u:ℝ) * S^5 ≤ u*S^200 := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hS (by norm_num : 5 ≤ 200)) (Nat.cast_nonneg _)
  have h1 : (u:ℝ) ≤ u*S^5 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS)
  have hcmp : (M:ℝ) * (pointRatio S : ℝ)^r < n * (B:ℝ) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
    linarith only [hN,ha,he,h5,h1,show (0:ℝ) < u by positivity]
  exact_mod_cast hcmp

end FormalDerivative.Szpiro.FieldProfile.Line
