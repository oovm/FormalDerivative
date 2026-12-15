import FormalDerivativeCollatz.CoupledVariance
import FormalDerivativeCollatz.CoupledMajority

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem normalized_mass {r k : ℕ} (hr : r ≤ k) (h : ℕ) :
    (2:ℝ)^k * distanceMass r h ≤ (2:ℝ)^r * distanceMass k h := by
  induction k,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_left (mass_grows k h)
      (by positivity : 0 ≤ (2:ℝ)^r)]

theorem early_variance_bound {r k : ℕ} (hr : r ≤ k) (h a : ℕ) :
    (2:ℝ)^k * squareMass r h ≤
      3 * Real.sqrt r * Real.sqrt k * 2^r * pairMiss k h a (2^k) := by
  have he : Real.sqrt (3*r) * Real.sqrt (3*k) = 3 * Real.sqrt r * Real.sqrt k := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [congrArg (· * (Real.sqrt r * Real.sqrt k))
      (Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  rw [pairMiss,pair_exact,← he]
  have h1 := mul_le_mul_of_nonneg_left (square_le_mass r h) (by positivity : 0 ≤ (2:ℝ)^k)
  have h2 := mul_le_mul_of_nonneg_left (normalized_mass hr h) (Real.sqrt_nonneg (3*r))
  have h3 := mul_le_mul_of_nonneg_left (mass_le_survival k h)
    (by positivity : 0 ≤ Real.sqrt (3*r) * (2:ℝ)^r)
  linarith only [h1,h2,h3]

/-- Sharp mean obstruction for every translated block of offsets and starting points. -/
theorem shift_lower {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) (a b : ℕ) :
    Real.sqrt r * (2:ℝ)^r * 2^k ≤
    6 * Real.sqrt k * ∑ i ∈ range (2^r), pairMiss k (b+i) a (2^k) := by
  have hv := sum_le_sum (s := range (2^r)) (fun i _ => early_variance_bound hk (b+i) a)
  rw [← mul_sum,← mul_sum,square_total] at hv
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt r * (2:ℝ)^r)
  have he := congrArg (· * ((2:ℝ)^r * 2^r * 2^k)) (Real.sq_sqrt (Nat.cast_nonneg r))
  linarith only [hv,he]

theorem local_lower {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) (a : ℕ) :
    Real.sqrt r * (2:ℝ)^r * 2^k ≤
    6 * Real.sqrt k * ∑ n ∈ range (2^k), localLoss k (a+n) (2^r) := by
  have h := shift_lower hr hk a 0
  simp only [pairMiss,zero_add] at h
  rw [sum_comm] at h
  exact h

end FormalDerivativeCollatz.Coupling
