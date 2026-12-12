import FormalDerivativeRiemann.DyadicPrimeObstruction

/-!
# 对半区间的乘法读数及奇端点的修正
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


/-- 区间 (⌊n/2⌋, n] 中素数的乘积。 -/
def intervalProduct (n : ℕ) : ℕ :=
  ∏ p ∈ Ico (n/2+1) (n+1) with p.Prime, p

theorem intervalProduct_pos (n : ℕ) : 0 < intervalProduct n :=
  prod_pos (fun _ hp => (mem_filter.mp hp).2.pos)

theorem primorial_split_half (n : ℕ) :
    primorial n = primorial (n/2) * intervalProduct n := by
  have h := primorial_add (n/2) (n - n/2)
  rw [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at h
  exact h

theorem intervalError_eq_log (n : ℕ) :
    intervalError n = Real.log (intervalProduct n) - ((n : ℝ) - ((n/2 : ℕ) : ℝ)) := by
  rw [intervalError, Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial,
    Nat.floor_natCast, Nat.floor_natCast, primorial_split_half n, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast primorial_ne_zero (n/2))
      (by exact_mod_cast (intervalProduct_pos n).ne')]
  ring

theorem odd_endpoint_obstruction :
    ¬ intervalProduct 5 ∣ Nat.choose 5 (5/2) := by decide

theorem intervalProduct_dvd_corrected_choose (n : ℕ) :
    intervalProduct n ∣ (n/2 + 1) * Nat.choose n (n/2) := by
  apply Finset.prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
  intro p hp
  obtain ⟨hp', hprime⟩ := mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hp'
  by_cases he : p = n/2+1
  · exact dvd_mul_of_dvd_left (dvd_of_eq he) _
  apply dvd_mul_of_dvd_right
  have hh : n = n/2 + (n-n/2) := by omega
  have hv := hprime.dvd_choose_add (show n/2 < p by omega)
    (show n-n/2 < p by omega) (by omega)
  rwa [← hh] at hv

theorem intervalProduct_exceeds_of_zero {ρ : ℂ} (hz : riemannZeta ρ = 0)
    {a : ℝ} (ha : 1 / 2 ≤ a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a <
      |Real.log (intervalProduct n) - ((n : ℝ) - ((n/2 : ℕ) : ℝ))| := by
  simpa only [intervalError_eq_log] using interval_error_exceeds_of_zero hz ha hρ C N

end FormalDerivativeRiemann.ClassicalZeta
