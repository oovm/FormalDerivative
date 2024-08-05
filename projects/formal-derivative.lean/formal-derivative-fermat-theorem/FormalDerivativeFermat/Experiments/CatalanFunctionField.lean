import FormalDerivative.Algebra.FunctionField
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination

/-!
# 函数域 Catalan 方程：`X^p - Y^q = 1`

常数纤维 `1` 不贡献任何根基素因子，Mason 链收紧为

`H + 1 ≤ deg rad(XY) ≤ deg X + deg Y ≤ H/p + H/q ≤ H`，

对一切 `p, q ≥ 2` 矛盾。互素条件由方程本身给出。

整数侧对照 `3^2 - 2^3 = 1`：同样的指数与加法关系在整数中有解。
迁移断点：多项式普通导数有独立的降次数上界 `deg W < deg A + deg B`，
整数上的乘法权重没有自动对应的大小界。
-/

namespace FormalDerivative

open Polynomial UniqueFactorizationMonoid

set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- 函数域 Catalan：`X^p - Y^q = 1`，`p, q ≥ 2`，则 `X, Y` 都是常数。 -/
theorem catalan_no_nonconstant {X Y : K[X]} {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hF : X ^ p - Y ^ q = 1) :
    X.natDegree = 0 ∧ Y.natDegree = 0 := by
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  by_cases hX0 : X = 0
  · subst hX0
    have hYq : Y ^ q = -1 := by
      rw [zero_pow hp0, zero_sub] at hF
      linear_combination -hF
    have hY0 : Y ≠ 0 := by
      intro h; rw [h, zero_pow hq0] at hYq
      norm_num at hYq
    have hd : q * Y.natDegree = 0 := by
      rw [← Polynomial.natDegree_pow, hYq, Polynomial.natDegree_neg,
        Polynomial.natDegree_one]
    exact ⟨Polynomial.natDegree_zero, (Nat.mul_eq_zero.mp hd).resolve_left hq0⟩
  · by_cases hY0 : Y = 0
    · subst hY0
      have hXp : X ^ p = 1 := by
        rw [zero_pow hq0, sub_zero] at hF
        exact hF
      have hd : p * X.natDegree = 0 := by
        rw [← Polynomial.natDegree_pow, hXp, Polynomial.natDegree_one]
      exact ⟨(Nat.mul_eq_zero.mp hd).resolve_left hp0, Polynomial.natDegree_zero⟩
    · -- 主情形：`A + B + C = 0`，`A = X^p`、`B = -(Y^q)`、`C = -1`
      set A : K[X] := X ^ p with hAdef
      set B : K[X] := -(Y ^ q) with hBdef
      set C : K[X] := (-1 : K[X]) with hCdef
      have hAn : A ≠ 0 := pow_ne_zero p hX0
      have hBn : B ≠ 0 := neg_ne_zero.mpr (pow_ne_zero q hY0)
      have hCn : C ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hsum0 : A + B + C = 0 := by
        rw [hAdef, hBdef, hCdef]
        rw [sub_eq_add_neg] at hF
        rw [← hF]
        abel
      have hsum1 : B + C + A = 0 := by
        rw [show B + C + A = A + B + C by abel, hsum0]
      have hsum2 : C + A + B = 0 := by
        rw [show C + A + B = A + B + C by abel, hsum0]
      have hcopAB : IsCoprime A B := by
        rw [hAdef, hBdef]
        refine ⟨1, 1, ?_⟩
        rw [one_mul, one_mul, ← sub_eq_add_neg]
        exact hF
      have hcopBC : IsCoprime B C := by
        rw [hBdef, hCdef]
        exact ((isCoprime_one_right : IsCoprime (Y ^ q) 1).neg_left).neg_right
      have hcopCA : IsCoprime C A := by
        rw [hCdef, hAdef]
        exact (isCoprime_one_left : IsCoprime 1 (X ^ p)).neg_left
      have hrad_eq : radical (A * B * C) = radical (X * Y) := by
        rw [hAdef, hBdef, hCdef]
        rw [show X ^ p * -(Y ^ q) * -1 = X ^ p * Y ^ q by ring]
        rw [radical_eq_iff_primeFactors_eq]
        rw [primeFactors_mul_eq_union (pow_ne_zero p hX0) (pow_ne_zero q hY0)]
        rw [primeFactors_pow _ hp0, primeFactors_pow _ hq0]
        rw [← primeFactors_mul_eq_union hX0 hY0]
      have hradle : (radical (A * B * C)).natDegree ≤
          X.natDegree + Y.natDegree := by
        rw [hrad_eq]
        calc (radical (X * Y)).natDegree ≤ (X * Y).natDegree :=
              natDegree_radical_le
          _ = X.natDegree + Y.natDegree := Polynomial.natDegree_mul hX0 hY0
      by_cases hw : Polynomial.wronskian A B = 0
      · obtain ⟨hAder, hBder⟩ := (IsCoprime.wronskian_eq_zero_iff hcopAB).mp hw
        have hXder : X.derivative = 0 := by
          rw [hAdef, Polynomial.derivative_pow] at hAder
          exact (mul_eq_zero.mp hAder).resolve_left
            (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp0))
              (pow_ne_zero (p - 1) hX0))
        have hYder : Y.derivative = 0 := by
          rw [hBdef, Polynomial.derivative_neg, Polynomial.derivative_pow,
            neg_eq_zero] at hBder
          exact (mul_eq_zero.mp hBder).resolve_left
            (mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hq0))
              (pow_ne_zero (q - 1) hY0))
        exact ⟨Polynomial.derivative_eq_zero.mp hXder,
          Polynomial.derivative_eq_zero.mp hYder⟩
      · have hw_bc : Polynomial.wronskian B C ≠ 0 := by
          rwa [← Polynomial.wronskian_eq_of_sum_zero hsum0]
        have hw_ca : Polynomial.wronskian C A ≠ 0 := by
          rwa [Polynomial.wronskian_eq_of_sum_zero hsum2]
        have hdegA : A.natDegree + 1 ≤ (radical (A * B * C)).natDegree := by
          have h := polynomial_abc_degree_of_wronskian_ne_zero
            hBn hCn hAn hcopBC hsum1 hw_bc
          have hprod : B * C * A = A * B * C := by ring
          rwa [hprod] at h
        have hdegB : B.natDegree + 1 ≤ (radical (A * B * C)).natDegree := by
          have h := polynomial_abc_degree_of_wronskian_ne_zero
            hCn hAn hBn hcopCA hsum2 hw_ca
          have hprod : C * A * B = A * B * C := by ring
          rwa [hprod] at h
        set H : ℕ := max A.natDegree B.natDegree with hHdef
        have hH : H + 1 ≤ (radical (A * B * C)).natDegree := by
          rw [hHdef]
          rcases max_choice A.natDegree B.natDegree with h | h
          · rw [h]
            exact hdegA
          · rw [h]
            exact hdegB
        by_cases hH0 : H = 0
        · have hAle : A.natDegree ≤ H := by
            rw [hHdef]
            exact le_max_left _ _
          have hBle : B.natDegree ≤ H := by
            rw [hHdef]
            exact le_max_right _ _
          have hdX : X.natDegree = 0 := by
            have : A.natDegree = 0 := by omega
            rw [hAdef, Polynomial.natDegree_pow] at this
            exact (Nat.mul_eq_zero.mp this).resolve_left hp0
          have hdY : Y.natDegree = 0 := by
            have : B.natDegree = 0 := by omega
            rw [hBdef, Polynomial.natDegree_neg, Polynomial.natDegree_pow] at this
            exact (Nat.mul_eq_zero.mp this).resolve_left hq0
          exact ⟨hdX, hdY⟩
        · have h1 : H + 1 ≤ X.natDegree + Y.natDegree :=
            hH.trans hradle
          have hpH : (p : ℚ) * X.natDegree ≤ (H : ℚ) := by
            have : A.natDegree ≤ H := by
              rw [hHdef]
              exact le_max_left _ _
            rw [hAdef, Polynomial.natDegree_pow] at this
            exact_mod_cast this
          have hqH : (q : ℚ) * Y.natDegree ≤ (H : ℚ) := by
            have : B.natDegree ≤ H := by
              rw [hHdef]
              exact le_max_right _ _
            rw [hBdef, Polynomial.natDegree_neg, Polynomial.natDegree_pow] at this
            exact_mod_cast this
          have hXle : (X.natDegree : ℚ) ≤ (H : ℚ) / p := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p)), mul_comm]
            exact hpH
          have hYle : (Y.natDegree : ℚ) ≤ (H : ℚ) / q := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < q)), mul_comm]
            exact hqH
          have hexp : (1 : ℚ) / p + (1 : ℚ) / q ≤ 1 := by
            have hp' : (1 : ℚ) / p ≤ (1 : ℚ) / 2 := by
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p))
                (by norm_num : (0 : ℚ) < 2)]
              simp only [one_mul]
              exact_mod_cast hp
            have hq' : (1 : ℚ) / q ≤ (1 : ℚ) / 2 := by
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < q))
                (by norm_num : (0 : ℚ) < 2)]
              simp only [one_mul]
              exact_mod_cast hq
            have h2 : (1 : ℚ) / 2 + (1 : ℚ) / 2 = 1 := by norm_num
            linarith
          have h1q : (H : ℚ) + 1 ≤ (X.natDegree : ℚ) + (Y.natDegree : ℚ) := by
            exact_mod_cast h1
          have hcontra : (H : ℚ) + 1 ≤ (H : ℚ) := by
            refine le_trans h1q ?_
            refine le_trans (add_le_add hXle hYle) ?_
            have : (H : ℚ) / p + (H : ℚ) / q =
                (H : ℚ) * ((1 : ℚ) / p + (1 : ℚ) / q) := by ring
            rw [this]
            refine (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)).trans ?_
            rw [mul_one]
          have : (H : ℚ) + 1 ≤ (H : ℚ) := hcontra
          linarith

/-! ## 整数侧对照

`3^2 - 2^3 = 1`：与函数域定理完全相同的指数与加法关系，在整数中确有解。
迁移断点在于多项式普通导数有独立的降次数上界 `deg W < deg A + deg B`，
整数上的乘法权重没有自动对应的大小界。 -/

example : (3 : ℤ) ^ 2 - (2 : ℤ) ^ 3 = 1 := by
  norm_num

end FormalDerivative
