import FormalDerivativeRiemann.FloorBlendDistance

/-!
# 素幂对数读数与阶乘的取整核
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


theorem log_factorial_floor_count (n N : ℕ) (hn : n ≤ N) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d * ((n/d : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (Icc 1 N).filter (fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.succ_ne_zero, ne_eq, not_false_eq_true,
        and_true]
      exact ⟨fun h => h.2, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),
        (Nat.le_of_dvd (by omega) h).trans hn⟩, h⟩⟩
    have he (d : ℕ) : ArithmeticFunction.vonMangoldt d * (((n+1)/d : ℕ) : ℝ) =
        ArithmeticFunction.vonMangoldt d * ((n/d : ℕ) : ℝ) +
          if d ∣ n+1 then ArithmeticFunction.vonMangoldt d else 0 := by
      rw [Nat.succ_div, Nat.cast_add, mul_add]
      split <;> simp
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_ne_zero n)), ih (by omega)]
    simp_rw [he]
    rw [sum_add_distrib, ← sum_filter, hd, ArithmeticFunction.vonMangoldt_sum, add_comm]

/-- 对任意有限缩放族，先对每一项精确分解，再交换有限求和。 -/
theorem floorBlend_prime_readout {ι : Type*} [Fintype ι] (w : ι → ℂ) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (n : ℕ) :
    (∑ i, w i * (Real.log ((⌊b i*n⌋₊).factorial : ℝ) : ℂ)) =
      ∑ d ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt d : ℂ) * floorBlend w b (n / (d : ℝ)) := by
  have h i : ⌊b i*n⌋₊ ≤ n := by
    have hh : b i*n ≤ (n : ℝ) := mul_le_of_le_one_left (by positivity) (hb i).2
    exact_mod_cast (Nat.floor_le (mul_nonneg (hb i).1.le (Nat.cast_nonneg n))).trans hh
  simp_rw [fun i => log_factorial_floor_count _ n (h i), ofReal_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [floorBlend, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [floorCount, ← mul_div_assoc, Nat.floor_div_natCast, ofReal_mul, ofReal_natCast]
  ring

end FormalDerivativeRiemann.ClassicalZeta
