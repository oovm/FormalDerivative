import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# 局部 jet：Euler 算子、普通微分与消失阶

取局部参数 `u = X`，在 `ℝ[X]` 上比较两个算子：

* `eulerOp = X * d/dX`，即 `u ∂u`；
* `Polynomial.derivative = d/dX`。

消失阶用截断系数定义：`HasVanishingOrder f r` 表示 `f` 的前 `r` 个系数全为零，
且第 `r` 个系数非零（也就是在 `0` 处恰有 `X` 进 `r` 阶）。

对单项式 `c X^r`（`c ≠ 0`，`r ≥ 1`）：

* `eulerOp^[k] (c X^r) = c r^k X^r`，任意次作用后消失阶仍是 `r`；
* `derivative^[k] (c X^r) = c (r)_k X^(r-k)`，每求一次导把消失阶降低一层，
  `k = r` 时得到非零常数。

这给出“求导次数不等于重数”的局部负对照：必须先说明是哪个对象、在哪一点、
相对于哪个参数取得重数，才能谈 theta 提升是否堆叠重数。
-/

namespace FormalDerivativeRiemann

/-- 局部 Euler 算子 `D = u ∂u = X * d/dX`。 -/
noncomputable def eulerOp (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X * Polynomial.derivative p

/-- Euler 算子在单项式 `c X^r` 上的取值：`D (c X^r) = c r X^r`。 -/
theorem eulerOp_C_mul_X_pow (c : ℝ) (r : ℕ) :
    eulerOp (Polynomial.C c * Polynomial.X ^ r) =
      Polynomial.C (c * (r : ℝ)) * Polynomial.X ^ r := by
  cases r with
  | zero => simp [eulerOp]
  | succ r =>
      rw [eulerOp, Polynomial.derivative_C_mul_X_pow,
        show r + 1 - 1 = r by omega, pow_succ]
      ring

/-- Euler 算子的迭代仍是同一单项式，只把系数乘以 `r^k`。 -/
theorem eulerOp_iter_C_mul_X_pow (c : ℝ) (r k : ℕ) :
    eulerOp^[k] (Polynomial.C c * Polynomial.X ^ r) =
      Polynomial.C (c * (r : ℝ) ^ k) * Polynomial.X ^ r := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, eulerOp_C_mul_X_pow, pow_succ]
      congr 1
      ring

/-- 普通微分在单项式上的迭代：`d^k (c X^r) = c (r)_k X^(r-k)`。 -/
theorem derivative_iter_C_mul_X_pow (c : ℝ) (r k : ℕ) :
    Polynomial.derivative^[k] (Polynomial.C c * Polynomial.X ^ r) =
      Polynomial.C (c * (Nat.descFactorial r k : ℝ)) * Polynomial.X ^ (r - k) := by
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    ← mul_assoc, ← Polynomial.C_mul]

/-- 截断系数意义下的精确消失阶：前 `r` 个系数为零，第 `r` 个系数非零。 -/
def HasVanishingOrder (f : Polynomial ℝ) (r : ℕ) : Prop :=
  (∀ j < r, f.coeff j = 0) ∧ f.coeff r ≠ 0

/-- 单项式 `c X^r`（`c ≠ 0`）在 `0` 处恰有消失阶 `r`。 -/
theorem hasVanishingOrder_C_mul_X_pow {c : ℝ} (hc : c ≠ 0) (r : ℕ) :
    HasVanishingOrder (Polynomial.C c * Polynomial.X ^ r) r := by
  constructor
  · intro j hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : j ≠ r := by omega
    simp [hne]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self]
    simpa using hc

/-- Euler 迭代保持消失阶：任意次 `u ∂u` 之后仍是 `r` 阶。 -/
theorem hasVanishingOrder_eulerOp_iter {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) :
    HasVanishingOrder (eulerOp^[k] (Polynomial.C c * Polynomial.X ^ r)) r := by
  rw [eulerOp_iter_C_mul_X_pow]
  apply hasVanishingOrder_C_mul_X_pow
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  exact mul_ne_zero hc (pow_ne_zero k hr0)

/-- Euler 迭代不会把阶降到 `r - 1`。 -/
theorem eulerOp_iter_not_lower_order {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) :
    ¬ HasVanishingOrder (eulerOp^[k] (Polynomial.C c * Polynomial.X ^ r)) (r - 1) := by
  intro h
  have hzero : (eulerOp^[k] (Polynomial.C c * Polynomial.X ^ r)).coeff (r - 1) = 0 := by
    have horder := hasVanishingOrder_eulerOp_iter hc hr k
    exact horder.1 (r - 1) (by omega)
  exact h.2 hzero

/-- 普通微分每作用一次降低一层消失阶（`k ≤ r`）。 -/
theorem hasVanishingOrder_derivative_iter {c : ℝ} (hc : c ≠ 0) {r k : ℕ}
    (hk : k ≤ r) :
    HasVanishingOrder (Polynomial.derivative^[k] (Polynomial.C c * Polynomial.X ^ r))
      (r - k) := by
  rw [derivative_iter_C_mul_X_pow]
  apply hasVanishingOrder_C_mul_X_pow
  have hd : Nat.descFactorial r k ≠ 0 :=
    (Nat.descFactorial_pos.mpr hk).ne'
  have hdr : (Nat.descFactorial r k : ℝ) ≠ 0 := by exact_mod_cast hd
  exact mul_ne_zero hc hdr

/-- 求导 `r` 次后得到非零常数：消失阶降到 `0`。 -/
theorem hasVanishingOrder_derivative_iter_self {c : ℝ} (hc : c ≠ 0) (r : ℕ) :
    HasVanishingOrder (Polynomial.derivative^[r] (Polynomial.C c * Polynomial.X ^ r)) 0 := by
  simpa using hasVanishingOrder_derivative_iter hc (r := r) (k := r) le_rfl

end FormalDerivativeRiemann
