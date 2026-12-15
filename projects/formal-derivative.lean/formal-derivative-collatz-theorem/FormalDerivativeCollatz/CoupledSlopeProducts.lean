import FormalDerivativeCollatz.CoupledSlopeCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem gain_le_iff_products {x y t s : ℕ} :
    gain x t ≤ gain y s ↔ 3^oddSteps t x * 2^s ≤ 3^oddSteps s y * 2^t := by
  have h := Real.log_le_log_iff (by positivity : (0:ℝ) < 3^oddSteps t x * 2^s)
    (by positivity : (0:ℝ) < 3^oddSteps s y * 2^t)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h
  rw [← show (3:ℝ)^oddSteps t x * 2^s ≤ 3^oddSteps s y * 2^t ↔
    3^oddSteps t x * 2^s ≤ 3^oddSteps s y * 2^t by norm_cast, ← h]
  unfold gain
  constructor <;> intro hl <;> linarith

theorem SlopeOptimal.products {y v s t : ℕ} (hy : SlopeOptimal y) (hv : 0 < v)
    (hm : shortcut^[s] v = shortcut^[t] y) :
    3^oddSteps s v * 2^t ≤ 3^oddSteps t y * 2^s :=
  gain_le_iff_products.mp (hy.2 v s t hv hm)

theorem SlopeOptimal.time_min {y v s t : ℕ} (hy : SlopeOptimal y) (hv : 0 < v)
    (hm : shortcut^[s] v = shortcut^[t] y) (ho : oddSteps t y ≤ oddSteps s v) : t ≤ s := by
  by_contra! ht
  apply (hy.products hv hm).not_gt
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide) ho)
    (Nat.pow_lt_pow_right (by decide) ht) (by positivity)

theorem SlopeOptimal.odd_max {y v s t : ℕ} (hy : SlopeOptimal y) (hv : 0 < v)
    (hm : shortcut^[s] v = shortcut^[t] y) (ht : s ≤ t) : oddSteps s v ≤ oddSteps t y := by
  by_contra! ho
  apply (hy.products hv hm).not_gt
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_right (by decide) ho)
    (Nat.pow_le_pow_right (by decide) ht) (by positivity)

end FormalDerivativeCollatz.Coupling
