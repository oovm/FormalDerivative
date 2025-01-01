import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

import FormalDerivativeFermat.Experiments.NumberFieldFermat

/-!
# 数域侧的独立不等式：积公式与对数权重的熵缺陷

函数域一侧的全局约束是 `deg div(ω) = 2g - 2`：非零微分的除子次数是常数，
它与费马方程无关，却把重数之和压成常数。本文件给出数域一侧对应的独立
约束，并把它落到可以验收的不等式上。

## 1. 积公式：archimedean 权重被局部权重钉死

对 `n ≠ 0`，

`log n = Σ_{p ∣ n} v_p(n) · log p`。

这是主除子次数为零的类比：archimedean 处的值不是自由参数，而是所有
`p` 进贡献之和。数域侧因此没有与解无关的常数余项：任何真实的失衡都必须
以 archimedean 质量为单位记账。

## 2. 熵缺陷：典范权重在任何费马解上都不配平

取 `D(t) = t · log |t|`（即 `ℓ(t) = log |t|`，`ℝ` 上的对数权重）。
若 `x, y, z > 0` 且 `x^n + y^n = z^n`，则

`D(z^n) - D(x^n) - D(y^n) = z^n · (α log (1/α) + β log (1/β))`，

其中 `α = x^n / z^n`、`β = y^n / z^n`，`α + β = 1`。右端严格为正，且不超过
`z^n · log 2`。也就是说，典范权重对任何真费马解都给出符号确定的缺陷：它
永远不配平，缺陷的大小由二元熵精确给出。

这与 `P¹` 上的精确缺陷公式 `|S| = deg f + 2 + defect` 平行：那边把亏格
信息压成常数，这边的余项不是常数，而是与 `z^n` 成正比的熵。

## 3. 与反例的关系

* `Q(√-7)` 的四次方反例位于复嵌入，`log` 没有实值符号，本文件的不等式
  不适用于它；能看见它的是复数域上的事实，而不是序事实。
* `Q(√5)` 的三次反例在两个实嵌入下坐标全正。第 3 节把不等式直接验证在
  它上面：缺陷严格为正。所以这条不等式**与解共存**，不能当作无解判据；
  它的作用是给出缺陷的精确大小与上界，供尺寸预算吸收。
-/

namespace FormalDerivative

open scoped BigOperators

/-! ## 1. 积公式 -/

section ProductFormula

/-- 乘积公式的乘法形式：`∏_{p ∣ n} p^{v_p(n)} = n`。 -/
theorem prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k)]
  exact Nat.prod_factorization_pow_eq_self hn

/-- 积公式（对数形式）：整数在 archimedean 处的对数等于各 `p` 进贡献之和。 -/
theorem log_eq_sum_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    conv_lhs => rw [← prod_primeFactors_pow_factorization hn]
    push_cast
    simp
  calc Real.log n
      = Real.log (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) := by rw [hprod]
    _ = ∑ p ∈ n.primeFactors, Real.log ((p : ℝ) ^ n.factorization p) :=
        Real.log_prod fun p hp =>
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Real.log_pow]

end ProductFormula

/-! ## 2. 典范对数权重与熵缺陷 -/

section Entropy

/-- 典范对数权重 `ℓ t = log |t|` 在 `ℝ` 的非零元上乘法加性。 -/
theorem isLogWeight_log_abs : IsLogWeight (fun t : ℝ => Real.log |t|) := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy
    change Real.log |x * y| = Real.log |x| + Real.log |y|
    rw [abs_mul, Real.log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy)]
  · simp

/-- 二元熵不超过 `log 2`（加权算术—几何平均不等式）。 -/
theorem entropy_le_log_two {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    α * Real.log (1 / α) + β * Real.log (1 / β) ≤ Real.log 2 := by
  have hp1 : (0 : ℝ) < 1 / α := by positivity
  have hp2 : (0 : ℝ) < 1 / β := by positivity
  have hamgm : (1 / α) ^ α * (1 / β) ^ β ≤ α * (1 / α) + β * (1 / β) :=
    Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le hp1.le hp2.le hαβ
  have hsum : α * (1 / α) + β * (1 / β) = 2 := by
    field_simp
    linarith
  rw [hsum] at hamgm
  have hpos : (0 : ℝ) < (1 / α) ^ α * (1 / β) ^ β :=
    mul_pos (Real.rpow_pos_of_pos hp1 α) (Real.rpow_pos_of_pos hp2 β)
  have hlog := Real.log_le_log hpos hamgm
  rw [Real.log_mul (Real.rpow_pos_of_pos hp1 α).ne' (Real.rpow_pos_of_pos hp2 β).ne',
    Real.log_rpow hp1, Real.log_rpow hp2] at hlog
  exact hlog

/-- 对数缺陷的代数恒等式：`A + B = C` 时

`C log C - A log A - B log B = C · (α log (C/A) + β log (C/B))`。 -/
theorem real_log_defect_eq {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hABC : A + B = C) :
    C * ((A / C) * Real.log (C / A) + (B / C) * Real.log (C / B)) =
      C * Real.log C - A * Real.log A - B * Real.log B := by
  calc C * ((A / C) * Real.log (C / A) + (B / C) * Real.log (C / B))
      = A * Real.log (C / A) + B * Real.log (C / B) := by
        field_simp
    _ = A * (Real.log C - Real.log A) + B * (Real.log C - Real.log B) := by
        rw [Real.log_div hC.ne' hA.ne', Real.log_div hC.ne' hB.ne']
    _ = C * Real.log C - A * Real.log A - B * Real.log B := by
        rw [← hABC]
        ring

/-- **熵缺陷恒等式**：`x^n + y^n = z^n` 时

`D(z^n) - D(x^n) - D(y^n) = z^n · (α log (1/α) + β log (1/β))`，

`D(t) = t log |t|`、`α = x^n / z^n`、`β = y^n / z^n`。 -/
theorem log_weight_defect_identity {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {n : ℕ} (hF : x ^ n + y ^ n = z ^ n) :
    z ^ n * Real.log |z ^ n| - x ^ n * Real.log |x ^ n| - y ^ n * Real.log |y ^ n| =
      z ^ n * ((x ^ n / z ^ n) * Real.log (z ^ n / x ^ n) +
        (y ^ n / z ^ n) * Real.log (z ^ n / y ^ n)) := by
  rw [abs_of_pos (pow_pos hz n), abs_of_pos (pow_pos hx n), abs_of_pos (pow_pos hy n)]
  exact (real_log_defect_eq (pow_pos hx n) (pow_pos hy n) (pow_pos hz n) hF).symm

/-- **典范权重不配平**：任何真费马解上缺陷严格为正。 -/
theorem log_weight_defect_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {n : ℕ} (hF : x ^ n + y ^ n = z ^ n) :
    0 < z ^ n * Real.log |z ^ n| - x ^ n * Real.log |x ^ n| - y ^ n * Real.log |y ^ n| := by
  rw [log_weight_defect_identity hx hy hz hF]
  have hA : (0 : ℝ) < x ^ n := pow_pos hx n
  have hB : (0 : ℝ) < y ^ n := pow_pos hy n
  have hC : (0 : ℝ) < z ^ n := pow_pos hz n
  have hCA : 1 < z ^ n / x ^ n := by
    rw [one_lt_div hA]
    linarith
  have hCB : 1 < z ^ n / y ^ n := by
    rw [one_lt_div hB]
    linarith
  have hlogCA : 0 < Real.log (z ^ n / x ^ n) := Real.log_pos hCA
  have hlogCB : 0 < Real.log (z ^ n / y ^ n) := Real.log_pos hCB
  have hα : 0 < x ^ n / z ^ n := div_pos hA hC
  have hβ : 0 < y ^ n / z ^ n := div_pos hB hC
  exact mul_pos hC (add_pos (mul_pos hα hlogCA) (mul_pos hβ hlogCB))

/-- **缺陷上界**：熵余项不超过 `z^n · log 2`（`x = y` 时熵取最大值）。 -/
theorem log_weight_defect_le {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {n : ℕ} (hF : x ^ n + y ^ n = z ^ n) :
    z ^ n * Real.log |z ^ n| - x ^ n * Real.log |x ^ n| - y ^ n * Real.log |y ^ n| ≤
      z ^ n * Real.log 2 := by
  rw [log_weight_defect_identity hx hy hz hF]
  have hA : (0 : ℝ) < x ^ n := pow_pos hx n
  have hB : (0 : ℝ) < y ^ n := pow_pos hy n
  have hC : (0 : ℝ) < z ^ n := pow_pos hz n
  have hαβ : x ^ n / z ^ n + y ^ n / z ^ n = 1 := by
    rw [← add_div, hF, div_self hC.ne']
  have h := entropy_le_log_two (div_pos hA hC) (div_pos hB hC) hαβ
  rw [one_div_div, one_div_div] at h
  exact mul_le_mul_of_nonneg_left h hC.le

/-- 配平方程对典范权重不可能成立：`D(x^n) + D(y^n) ≠ D(z^n)`。 -/
theorem log_weight_not_balanced {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {n : ℕ} (hF : x ^ n + y ^ n = z ^ n) :
    x ^ n * Real.log |x ^ n| + y ^ n * Real.log |y ^ n| ≠ z ^ n * Real.log |z ^ n| := by
  have h := log_weight_defect_pos hx hy hz hF
  intro hb
  linarith

/-- 归一化到 `u^n + v^n = 1` 的形式：配平假设 `D(u^n) + D(v^n) = D(1)` 不成立。 -/
theorem log_weight_balance_impossible {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {n : ℕ}
    (hF : u ^ n + v ^ n = 1) :
    u ^ n * Real.log |u ^ n| + v ^ n * Real.log |v ^ n| ≠ 0 := by
  have h := log_weight_defect_pos hu hv (by norm_num : (0 : ℝ) < 1) (by simpa using hF)
  simp only [one_pow, abs_one, Real.log_one, mul_zero, zero_sub] at h
  intro hb
  linarith

/-- 归一化形式：除以 `n` 后缺陷是 `z^n / n` 乘二元熵。 -/
theorem fermat_log_defect_eq {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {n : ℕ} (hn : 0 < n) (hF : x ^ n + y ^ n = z ^ n) :
    z ^ n * Real.log z - x ^ n * Real.log x - y ^ n * Real.log y =
      (z ^ n / (n : ℝ)) * ((x ^ n / z ^ n) * Real.log (z ^ n / x ^ n) +
        (y ^ n / z ^ n) * Real.log (z ^ n / y ^ n)) := by
  have hA : (0 : ℝ) < x ^ n := pow_pos hx n
  have hB : (0 : ℝ) < y ^ n := pow_pos hy n
  have hC : (0 : ℝ) < z ^ n := pow_pos hz n
  have hxlog : Real.log x = Real.log (x ^ n) / (n : ℝ) := by
    rw [Real.log_pow]
    field_simp
  have hylog : Real.log y = Real.log (y ^ n) / (n : ℝ) := by
    rw [Real.log_pow]
    field_simp
  have hzlog : Real.log z = Real.log (z ^ n) / (n : ℝ) := by
    rw [Real.log_pow]
    field_simp
  calc z ^ n * Real.log z - x ^ n * Real.log x - y ^ n * Real.log y
      = (z ^ n * Real.log (z ^ n) - x ^ n * Real.log (x ^ n) -
          y ^ n * Real.log (y ^ n)) / (n : ℝ) := by
        rw [hxlog, hylog, hzlog]
        field_simp
    _ = (z ^ n * ((x ^ n / z ^ n) * Real.log (z ^ n / x ^ n) +
          (y ^ n / z ^ n) * Real.log (z ^ n / y ^ n))) / (n : ℝ) := by
        rw [← real_log_defect_eq hA hB hC hF]
    _ = (z ^ n / (n : ℝ)) * ((x ^ n / z ^ n) * Real.log (z ^ n / x ^ n) +
          (y ^ n / z ^ n) * Real.log (z ^ n / y ^ n)) := by
        ring

/-- 归一化缺陷严格为正。 -/
theorem fermat_log_defect_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {n : ℕ} (hn : 0 < n) (hF : x ^ n + y ^ n = z ^ n) :
    0 < z ^ n * Real.log z - x ^ n * Real.log x - y ^ n * Real.log y := by
  rw [fermat_log_defect_eq hx hy hz hn hF]
  have hA : (0 : ℝ) < x ^ n := pow_pos hx n
  have hB : (0 : ℝ) < y ^ n := pow_pos hy n
  have hC : (0 : ℝ) < z ^ n := pow_pos hz n
  have hCA : 1 < z ^ n / x ^ n := by
    rw [one_lt_div hA]
    linarith
  have hCB : 1 < z ^ n / y ^ n := by
    rw [one_lt_div hB]
    linarith
  have hlogCA : 0 < Real.log (z ^ n / x ^ n) := Real.log_pos hCA
  have hlogCB : 0 < Real.log (z ^ n / y ^ n) := Real.log_pos hCB
  have hα : 0 < x ^ n / z ^ n := div_pos hA hC
  have hβ : 0 < y ^ n / z ^ n := div_pos hB hC
  exact mul_pos (div_pos hC (by exact_mod_cast hn))
    (add_pos (mul_pos hα hlogCA) (mul_pos hβ hlogCB))

/-- 归一化缺陷的熵上界：`z^n log z - x^n log x - y^n log y ≤ (z^n/n) log 2`。 -/
theorem fermat_log_defect_le {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {n : ℕ} (hn : 0 < n) (hF : x ^ n + y ^ n = z ^ n) :
    z ^ n * Real.log z - x ^ n * Real.log x - y ^ n * Real.log y ≤
      (z ^ n / (n : ℝ)) * Real.log 2 := by
  rw [fermat_log_defect_eq hx hy hz hn hF]
  have hA : (0 : ℝ) < x ^ n := pow_pos hx n
  have hB : (0 : ℝ) < y ^ n := pow_pos hy n
  have hC : (0 : ℝ) < z ^ n := pow_pos hz n
  have hαβ : x ^ n / z ^ n + y ^ n / z ^ n = 1 := by
    rw [← add_div, hF, div_self hC.ne']
  have h := entropy_le_log_two (div_pos hA hC) (div_pos hB hC) hαβ
  rw [one_div_div, one_div_div] at h
  exact mul_le_mul_of_nonneg_left h (div_pos hC (by exact_mod_cast hn)).le

end Entropy

/-! ## 3. 反例检验：`Q(√5)` 的三次解 -/

section SqrtFiveCheck

/-- `(9+√5)^3 + (9-√5)^3 = 12^3` 在 `ℝ` 中成立（两个实嵌入之一）。
另一个嵌入只是交换两个加数。 -/
theorem cubic_sqrt_five_real :
    (9 + Real.sqrt 5) ^ 3 + (9 - Real.sqrt 5) ^ 3 = (12 : ℝ) ^ 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- 典范权重在 `Q(√5)` 的三次反例上缺陷仍严格为正：不等式与解共存。 -/
theorem cubic_sqrt_five_log_defect_pos :
    0 < (12 : ℝ) ^ 3 * Real.log 12 - (9 + Real.sqrt 5) ^ 3 * Real.log (9 + Real.sqrt 5) -
      (9 - Real.sqrt 5) ^ 3 * Real.log (9 - Real.sqrt 5) :=
  fermat_log_defect_pos cubic_sqrt_five_positive.1 cubic_sqrt_five_positive.2
    (by norm_num) (by norm_num) cubic_sqrt_five_real

end SqrtFiveCheck

end FormalDerivative
