import FormalDerivativeRiemann.DedekindInverseRecurrence

/-!
# 由同一个非负素理想幂核逐项控制卷积逆的绝对值
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem normCount_real (n : ℕ) : (‖normCount K n‖ : ℂ) = normCount K n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [normCount_apply K hn,Complex.norm_natCast,Complex.ofReal_natCast]

theorem normCount_log_eq (n : ℕ) :
    ‖Complex.log n‖ * ‖normCount K n‖ =
      ∑ d ∈ n.divisors, ‖normMangoldt K d‖ * ‖normCount K (n / d)‖ := by
  rw [← norm_mul,← normMangoldt_divisor_sum,
    Nat.sum_divisorsAntidiagonal (fun i j => normMangoldt K i * normCount K j)]
  have hu : 0 ≤ ∑ d ∈ n.divisors, ‖normMangoldt K d‖ * ‖normCount K (n/d)‖ :=
    sum_nonneg fun d _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  conv_rhs => rw [← Real.norm_of_nonneg hu,← Complex.norm_real]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,normMangoldt_real,normCount_real]

theorem normInverse_le_normCount (n : ℕ) : ‖normInverse K n‖ ≤ ‖normCount K n‖ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases h₁ : n = 1
    · simp [h₁,normCount_one,normInverse_one]
    have hl : 0 < ‖Complex.log n‖ := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg _),
        Complex.norm_real]
      exact norm_pos_iff.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    apply le_of_mul_le_mul_left _ hl
    rw [normCount_log_eq,← norm_mul,normInverse_divisor_sum,norm_neg,
      Nat.sum_divisorsAntidiagonal (fun i j => normMangoldt K i * normInverse K j)]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    rw [norm_mul]
    have hpos := Nat.pos_of_mem_divisors hd
    by_cases he : d = 1
    · have hz : ‖normMangoldt K 1‖ = 0 :=
        le_antisymm (by simpa using normMangoldt_le_vonMangoldt K 1) (norm_nonneg _)
      simp [he,hz]
    exact mul_le_mul_of_nonneg_left (ih (n/d) (Nat.div_lt_self (by omega) (by omega)))
      (norm_nonneg _)

end FormalDerivativeRiemann.Dedekind
