import FormalDerivativeRiemann.DedekindMovingCompensation

/-!
# 理想计数的卷积逆：带负号的形式对数导数递推
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem normInverse_one : normInverse K 1 = 1 := by
  simpa only [normCount_one,one_mul] using (normCount_inverse K).one_mul

theorem normInverse_derivation :
    FormalDerivative.convolutionDerivation (fun n => Complex.log n) (normInverse K) =
      -(normMangoldt K * normInverse K) := by
  let ℓ : ℕ → ℂ := fun n => Complex.log n
  have hlog (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : ℓ (a*b) = ℓ a + ℓ b := by
    unfold ℓ
    rw [← ofReal_natCast,← ofReal_natCast a,← ofReal_natCast b,
      ← ofReal_log (Nat.cast_nonneg _),← ofReal_log (Nat.cast_nonneg _),
      ← ofReal_log (Nat.cast_nonneg _),Nat.cast_mul,
      Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb),ofReal_add]
  have h₁ : FormalDerivative.convolutionDerivation ℓ (1 : ArithmeticFunction ℂ) = 0 := by
    ext n
    by_cases hn : n = 1 <;> simp [FormalDerivative.convolutionDerivation,ℓ,hn,
      ArithmeticFunction.one_apply]
  have h := FormalDerivative.convolutionDerivation_mul ℓ hlog (normCount K) (normInverse K)
  rw [(normCount_inverse K).1,h₁] at h
  have he : FormalDerivative.convolutionDerivation ℓ (normCount K) * normInverse K =
      normMangoldt K := logDerivative_normCount K
  rw [he] at h
  have hh := congrArg (fun f : ArithmeticFunction ℂ => normInverse K * f) h
  simp only [mul_zero,mul_add,← mul_assoc,(normCount_inverse K).2,one_mul] at hh
  rw [mul_comm (normInverse K) (normMangoldt K)] at hh
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hh.symm)

theorem normInverse_divisor_sum (n : ℕ) :
    Complex.log n * normInverse K n =
      -(∑ x ∈ n.divisorsAntidiagonal, normMangoldt K x.1 * normInverse K x.2) := by
  change FormalDerivative.convolutionDerivation (fun n => Complex.log n) (normInverse K) n = _
  rw [normInverse_derivation,ArithmeticFunction.neg_apply,ArithmeticFunction.mul_apply]

end FormalDerivativeRiemann.Dedekind
