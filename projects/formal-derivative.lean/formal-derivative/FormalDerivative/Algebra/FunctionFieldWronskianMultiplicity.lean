import FormalDerivative.Algebra.FunctionFieldRatFuncPlace
import FormalDerivative.Algebra.WronskianChain

/-!
# 多项式 Wronskian 的局部重数下界

Mason–Stothers 的有限位置局部界最终归结为多项式 Wronskian

`W = A'·B − A·B'`（`A + B = C`）

在不可约多项式 `p` 处的重数下界。本文件证明两条下界：

* **总和下界**（`polynomial_multiplicity_wronskian_ge_sub_one`）：
  `mult_p W + 1 ≥ max(k,l,m) + min(k,l,m)`，其中 `k,l,m` 是 `A,B,C` 的重数；
* **等重数下界**（`polynomial_multiplicity_wronskian_ge_two`）：
  若 `k = l = m`，则 `mult_p W ≥ 2k`。

第一条用 Wronskian 链式整除（`polynomial_pow_add_sub_one_dvd_wronskian`）加上
“和的重数等于最小重数”（`emultiplicity_add_eq_min`）；第二条用两边同乘 `p^k`
时 Wronskian 严格变出 `p^(2k)` 的恒等式（`wronskian_pow_mul_pow`）。
-/

namespace FormalDerivative

open Polynomial

noncomputable section

set_option maxHeartbeats 2000000

variable {F : Type*} [Field F] [DecidableEq F]

/-! ## Wronskian 的齐次性 -/

/-- 两边同乘 `p` 时 Wronskian 变为 `p²` 倍。 -/
theorem wronskian_mul_mul (p x y : Polynomial F) :
    Polynomial.derivative (p * x) * (p * y) - (p * x) * Polynomial.derivative (p * y) =
      p ^ 2 * (Polynomial.derivative x * y - x * Polynomial.derivative y) := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
  ring

/-- 两边同乘 `p^k` 时 Wronskian 变为 `p^(2k)` 倍。 -/
theorem wronskian_pow_mul_pow (p : Polynomial F) (k : ℕ) (x y : Polynomial F) :
    Polynomial.derivative (p ^ k * x) * (p ^ k * y) -
        (p ^ k * x) * Polynomial.derivative (p ^ k * y) =
      p ^ (2 * k) * (Polynomial.derivative x * y - x * Polynomial.derivative y) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hx : p ^ (k + 1) * x = p * (p ^ k * x) := by rw [pow_succ]; ring
      have hy : p ^ (k + 1) * y = p * (p ^ k * y) := by rw [pow_succ]; ring
      rw [hx, hy, wronskian_mul_mul, ih, ← mul_assoc, ← pow_add]
      congr 1
      ring

/-- 等重数情形的整除：`p^k` 同时整除 `A, B` 时 `p^(2k)` 整除 Wronskian。 -/
theorem polynomial_pow_two_mul_dvd_wronskian (p : Polynomial F) {A B : Polynomial F} {k : ℕ}
    (hA : p ^ k ∣ A) (hB : p ^ k ∣ B) :
    p ^ (2 * k) ∣ Polynomial.derivative A * B - A * Polynomial.derivative B := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  exact ⟨_, wronskian_pow_mul_pow p k a b⟩

/-- 加法关系下 `W(A,C) = W(A,B)`。 -/
theorem wronskian_eq_of_add {A B C : Polynomial F} (h : A + B = C) :
    Polynomial.derivative A * C - A * Polynomial.derivative C =
      Polynomial.derivative A * B - A * Polynomial.derivative B := by
  rw [← h, Polynomial.derivative_add]
  ring

/-! ## 重数下界 -/

/-- 等重数情形：`mult_p A = mult_p B` 时 `W` 的重数至少是两倍。 -/
theorem polynomial_multiplicity_wronskian_ge_two {p A B : Polynomial F}
    (hp : Irreducible p) (hW : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0)
    (hk : multiplicity p A = multiplicity p B) :
    2 * multiplicity p A ≤ multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) := by
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hdvd : p ^ (2 * multiplicity p A) ∣
      Polynomial.derivative A * B - A * Polynomial.derivative B := by
    refine polynomial_pow_two_mul_dvd_wronskian p (pow_multiplicity_dvd p A) ?_
    rw [hk]
    exact pow_multiplicity_dvd p B
  have hfin : FiniteMultiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) :=
    FiniteMultiplicity.of_prime_left hprime hW
  exact (FiniteMultiplicity.pow_dvd_iff_le_multiplicity hfin).mp hdvd

/-- 最小重数不超过和的重数。 -/
theorem min_multiplicity_le_multiplicity_add {p A B : Polynomial F} (hp : Irreducible p)
    {C : Polynomial F} (h : A + B = C) (hC : C ≠ 0) :
    min (multiplicity p A) (multiplicity p B) ≤ multiplicity p C := by
  set j := min (multiplicity p A) (multiplicity p B) with hj
  have hA : p ^ j ∣ A := dvd_trans (pow_dvd_pow p (min_le_left _ _)) (pow_multiplicity_dvd p A)
  have hB : p ^ j ∣ B := dvd_trans (pow_dvd_pow p (min_le_right _ _)) (pow_multiplicity_dvd p B)
  have hCj : p ^ j ∣ C := by rw [← h]; exact dvd_add hA hB
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hfin : FiniteMultiplicity p C := FiniteMultiplicity.of_prime_left hprime hC
  exact (FiniteMultiplicity.pow_dvd_iff_le_multiplicity hfin).mp hCj

/-- **总和下界**：`max(k,l,m) + min(k,l,m) ≤ mult_p W + 1`。 -/
theorem polynomial_multiplicity_wronskian_ge_sub_one {p A B C : Polynomial F}
    (hp : Irreducible p) (h : A + B = C)
    (hW : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0) (hC : C ≠ 0) :
    max (multiplicity p A) (max (multiplicity p B) (multiplicity p C)) +
      min (multiplicity p A) (min (multiplicity p B) (multiplicity p C)) ≤
      multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) + 1 := by
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  -- 三种配对的重数下界（带下溢保护）
  have hAB : multiplicity p A + multiplicity p B ≤
      multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) + 1 := by
    rcases Nat.eq_zero_or_pos (multiplicity p A + multiplicity p B) with h0 | hpos
    · omega
    · have hdvd : p ^ (multiplicity p A + multiplicity p B - 1) ∣
          Polynomial.derivative A * B - A * Polynomial.derivative B :=
        polynomial_pow_add_sub_one_dvd_wronskian p
          (k := multiplicity p A) (l := multiplicity p B)
          (pow_multiplicity_dvd p A) (pow_multiplicity_dvd p B) (by omega)
      have hfin : FiniteMultiplicity p
          (Polynomial.derivative A * B - A * Polynomial.derivative B) :=
        FiniteMultiplicity.of_prime_left hprime hW
      have := (FiniteMultiplicity.pow_dvd_iff_le_multiplicity hfin).mp hdvd
      omega
  have hAC : multiplicity p A + multiplicity p C ≤
      multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) + 1 := by
    suffices h' : multiplicity p A + multiplicity p C ≤
        multiplicity p (Polynomial.derivative A * C - A * Polynomial.derivative C) + 1 by
      rwa [wronskian_eq_of_add h] at h'
    rcases Nat.eq_zero_or_pos (multiplicity p A + multiplicity p C) with h0 | hpos
    · omega
    · have hdvd : p ^ (multiplicity p A + multiplicity p C - 1) ∣
          Polynomial.derivative A * C - A * Polynomial.derivative C :=
        polynomial_pow_add_sub_one_dvd_wronskian p
          (k := multiplicity p A) (l := multiplicity p C)
          (pow_multiplicity_dvd p A) (pow_multiplicity_dvd p C) (by omega)
      have hfin : FiniteMultiplicity p
          (Polynomial.derivative A * C - A * Polynomial.derivative C) :=
        FiniteMultiplicity.of_prime_left hprime (by
          rw [wronskian_eq_of_add h]
          exact hW)
      have := (FiniteMultiplicity.pow_dvd_iff_le_multiplicity hfin).mp hdvd
      omega
  have hBC : multiplicity p B + multiplicity p C ≤
      multiplicity p (Polynomial.derivative A * B - A * Polynomial.derivative B) + 1 := by
    -- 用 `W(B,C)` 并以 `W(A,B)` 表达
    have hident : Polynomial.derivative B * C - B * Polynomial.derivative C =
        -(Polynomial.derivative A * B - A * Polynomial.derivative B) := by
      rw [← h, Polynomial.derivative_add]; ring
    rcases Nat.eq_zero_or_pos (multiplicity p B + multiplicity p C) with h0 | hpos
    · omega
    · have hdvd : p ^ (multiplicity p B + multiplicity p C - 1) ∣
          Polynomial.derivative B * C - B * Polynomial.derivative C :=
        polynomial_pow_add_sub_one_dvd_wronskian p
          (k := multiplicity p B) (l := multiplicity p C)
          (pow_multiplicity_dvd p B) (pow_multiplicity_dvd p C) (by omega)
      rw [hident, dvd_neg] at hdvd
      have hfin : FiniteMultiplicity p
          (Polynomial.derivative A * B - A * Polynomial.derivative B) :=
        FiniteMultiplicity.of_prime_left hprime hW
      have := (FiniteMultiplicity.pow_dvd_iff_le_multiplicity hfin).mp hdvd
      omega
  have hmin : min (multiplicity p A) (multiplicity p B) ≤ multiplicity p C :=
    min_multiplicity_le_multiplicity_add hp h hC
  -- 综合
  simp only [max_def, min_def] at hAB hAC hBC hmin ⊢
  split_ifs at hAB hAC hBC hmin ⊢ <;> omega

end

end FormalDerivative
