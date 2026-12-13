import FormalDerivativeRiemann.DedekindInverseMean

/-!
# 理想计数卷积逆：两份长尾在平方截断以内没有贡献
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def inversePrefix (U : ℕ) : ArithmeticFunction ℂ where
  toFun n := if n ≤ U then normInverse K n else 0
  map_zero' := by simp

theorem inversePrefix_apply (U n : ℕ) :
    inversePrefix K U n = if n ≤ U then normInverse K n else 0 := rfl

theorem inverseTail_square_vanish {U n : ℕ} (hn : n < (U+1)^2) :
    ((normInverse K - inversePrefix K U) * (normInverse K - inversePrefix K U)) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun ⟨i,j⟩ hij => ?_
  have h : i*j = n := (Nat.mem_divisorsAntidiagonal.mp hij).1
  have hor : i ≤ U ∨ j ≤ U := by
    by_contra! ht
    rw [sq, ← h] at hn
    exact hn.not_ge (Nat.mul_le_mul ht.1 ht.2)
  rcases hor with hi | hj
  · simp [inversePrefix_apply,hi]
  · simp [inversePrefix_apply,hj]

theorem inversePrefix_reconstruct {U n : ℕ} (hn : n < (U+1)^2) :
    normInverse K n = 2 * inversePrefix K U n -
      (inversePrefix K U * (inversePrefix K U * normCount K)) n := by
  let B := normInverse K
  let T := inversePrefix K U
  let A := normCount K
  have hv : ((B-T) * (B-T) * A) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero fun d hd => ?_
    have hm := Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hd)
    have hd' := Nat.le_of_dvd (Nat.pos_of_ne_zero hm.2) hm.1
    rw [show ((B-T)*(B-T)) d.1 = 0 from inverseTail_square_vanish K (hd'.trans_lt hn),zero_mul]
  have hBA : B * A = 1 := (normCount_inverse K).2
  have he : (B-T) * (B-T) * A = B - (T + T) + T * (T*A) := by
    calc
      _ = B * (B*A) - (T * (B*A) + T * (B*A)) + T * (T*A) := by ring
      _ = _ := by rw [hBA,mul_one,mul_one]
  rw [he] at hv
  change B n = 2 * T n - (T * (T*A)) n
  change B n - (T n + T n) + (T * (T*A)) n = 0 at hv
  linear_combination hv

end FormalDerivativeRiemann.Dedekind
