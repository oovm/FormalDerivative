import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

import FormalDerivativeFermat.NumberField.NumberFieldFermat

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

## 3. 反例检验

* `Q(√-7)` 的四次方反例位于复嵌入，`log` 没有实值符号，本文件的不等式
  不适用于它；能看见它的是复数域上的事实，而不是序事实。
* `Q(√5)` 的三次反例在两个实嵌入下坐标全正。第 3 节把不等式直接验证在
  它上面：缺陷严格为正。所以这条不等式**与解共存**，不能当作无解判据；
  它的作用是给出缺陷的精确大小与上界，供尺寸预算吸收。

## 4. 权重本身的高度界

`M_w(N) = Σ_{p ∣ N} v_p(N) |w p|`。若每个素数上的权重满足 `|w p| ≤ C log p`，
则 `M_w(N) ≤ C log N`。这是 `deg W = deg p + deg q - 1` 在数域侧的对应物：
局部界经积公式求和成为整体界，且与任何方程无关。于是权重不再是自由参数：
它的总成本被高度控制，典范权重（`C = 1`）就是成本最大者。

## 5. 缺陷的下界

与第 2 节的上界合起来，典范权重的缺陷被夹在

`2 x^n y^n / z^n < D(z^n) - D(x^n) - D(y^n) ≤ z^n log 2`。

下界说明缺陷不可能任意小，上界说明它至多与解本身同阶。两侧都不涉及解的
存在性，因此与第 3 节的反例相容。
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

/-! ## 4. 权重本身的高度界 -/

section WeightHeight

/-- 实值加权对数大小 `M_w(N) = Σ_{p ∣ N} v_p(N) · |w p|`，是框架里
`weightedLogSize` 的实值版本。 -/
noncomputable def realWeightedLogSize (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * |w p|

/-- **权重的高度界**：每个素数上的权重若满足 `|w p| ≤ C log p`，则任何
`N ≠ 0` 的加权大小不超过 `C log N`。局部界经积公式求和后成为整体界，
与任何方程无关。 -/
theorem realWeightedLogSize_le {w : ℕ → ℝ} {C : ℝ}
    (hw : ∀ p, p.Prime → |w p| ≤ C * Real.log p) {N : ℕ} (hN : N ≠ 0) :
    realWeightedLogSize w N ≤ C * Real.log N := by
  have hstep : realWeightedLogSize w N ≤
      ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * (C * Real.log p) := by
    refine Finset.sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_left (hw p (Nat.prime_of_mem_primeFactors hp)) (by positivity)
  have hcalc : ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * (C * Real.log p) =
      C * Real.log N := by
    rw [log_eq_sum_primeFactors hN, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith

/-- 幂上的高度界：`M_w(x^n) ≤ C n log x`。 -/
theorem realWeightedLogSize_pow_le {w : ℕ → ℝ} {C : ℝ}
    (hw : ∀ p, p.Prime → |w p| ≤ C * Real.log p) {x : ℕ} (hx : x ≠ 0) (n : ℕ) :
    realWeightedLogSize w (x ^ n) ≤ C * n * Real.log x := by
  have h := realWeightedLogSize_le hw (pow_ne_zero n hx)
  have hlog : Real.log ((x ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log x := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog] at h
  calc realWeightedLogSize w (x ^ n) ≤ C * ((n : ℝ) * Real.log x) := h
    _ = C * n * Real.log x := by ring

/-- 费马三元组两项的权重成本：`M_w(x^n) + M_w(y^n) ≤ C n (log x + log y)`，
与 `x^n + y^n = z^n` 无关。 -/
theorem fermat_weighted_cost_le {w : ℕ → ℝ} {C : ℝ}
    (hw : ∀ p, p.Prime → |w p| ≤ C * Real.log p) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (n : ℕ) :
    realWeightedLogSize w (x ^ n) + realWeightedLogSize w (y ^ n) ≤
      C * n * (Real.log x + Real.log y) := by
  have hx' := realWeightedLogSize_pow_le hw hx n
  have hy' := realWeightedLogSize_pow_le hw hy n
  calc realWeightedLogSize w (x ^ n) + realWeightedLogSize w (y ^ n)
      ≤ C * n * Real.log x + C * n * Real.log y := add_le_add hx' hy'
    _ = C * n * (Real.log x + Real.log y) := by ring

/-- **权重被消去**：对任何非负 `R`（取 `R = radical (x^n y^n z^n)` 即可），
纯根式不等式 `R · Cn(log x + log y) < z^n` 已足以推出尺寸预算
`R · (M_w(x^n) + M_w(y^n)) < z^n`。条件性排除里剩下的唯一输入是 radical
比较，权重不再有自由度。 -/
theorem fermat_budget_of_radical_bound {w : ℕ → ℝ} {C R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ p, p.Prime → |w p| ≤ C * Real.log p) {x y z n : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hrad : R * (C * n * (Real.log x + Real.log y)) < (z ^ n : ℝ)) :
    R * (realWeightedLogSize w (x ^ n) + realWeightedLogSize w (y ^ n)) < (z ^ n : ℝ) := by
  have hcost := fermat_weighted_cost_le hw hx hy n
  calc R * (realWeightedLogSize w (x ^ n) + realWeightedLogSize w (y ^ n))
      ≤ R * (C * n * (Real.log x + Real.log y)) := mul_le_mul_of_nonneg_left hcost hR
    _ < (z ^ n : ℝ) := hrad

end WeightHeight

/-! ## 5. 缺陷的下界 -/

section DefectLowerBound

/-- 熵的下界：`2 α β < α log (1/α) + β log (1/β)`（`α + β = 1`，`α, β > 0`）。 -/
theorem two_mul_mul_lt_entropy {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    2 * α * β < α * Real.log (1 / α) + β * Real.log (1 / β) := by
  have hα1 : α ≠ 1 := by
    intro h
    nlinarith
  have hβ1 : β ≠ 1 := by
    intro h
    nlinarith
  have h1 : 1 - α < Real.log (1 / α) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_lt_sub_one_of_pos hα hα1]
  have h2 : 1 - β < Real.log (1 / β) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_lt_sub_one_of_pos hβ hβ1]
  have h3 : 2 * α * β = α * (1 - α) + β * (1 - β) := by
    linear_combination (α + β) * hαβ
  rw [h3]
  exact add_lt_add (mul_lt_mul_of_pos_left h1 hα) (mul_lt_mul_of_pos_left h2 hβ)

/-- **缺陷的下界**：`2 x^n y^n / z^n < D(z^n) - D(x^n) - D(y^n)`。 -/
theorem log_weight_defect_ge {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {n : ℕ} (hF : x ^ n + y ^ n = z ^ n) :
    2 * (x ^ n * y ^ n) / z ^ n <
      z ^ n * Real.log |z ^ n| - x ^ n * Real.log |x ^ n| - y ^ n * Real.log |y ^ n| := by
  rw [log_weight_defect_identity hx hy hz hF]
  have hA : (0 : ℝ) < x ^ n := pow_pos hx n
  have hB : (0 : ℝ) < y ^ n := pow_pos hy n
  have hC : (0 : ℝ) < z ^ n := pow_pos hz n
  have hαβ : x ^ n / z ^ n + y ^ n / z ^ n = 1 := by
    rw [← add_div, hF, div_self hC.ne']
  have h := two_mul_mul_lt_entropy (div_pos hA hC) (div_pos hB hC) hαβ
  rw [one_div_div, one_div_div] at h
  have hmul := mul_lt_mul_of_pos_left h hC
  have hsimp : z ^ n * (2 * (x ^ n / z ^ n) * (y ^ n / z ^ n)) =
      2 * (x ^ n * y ^ n) / z ^ n := by
    field_simp
  rwa [hsimp] at hmul

/-- **两侧窗口**：`2 x^n y^n / z^n < 缺陷 ≤ z^n log 2`。 -/
theorem log_weight_defect_window {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {n : ℕ} (hF : x ^ n + y ^ n = z ^ n) :
    2 * (x ^ n * y ^ n) / z ^ n <
        z ^ n * Real.log |z ^ n| - x ^ n * Real.log |x ^ n| - y ^ n * Real.log |y ^ n| ∧
      z ^ n * Real.log |z ^ n| - x ^ n * Real.log |x ^ n| - y ^ n * Real.log |y ^ n| ≤
        z ^ n * Real.log 2 :=
  ⟨log_weight_defect_ge hx hy hz hF, log_weight_defect_le hx hy hz hF⟩

end DefectLowerBound

end FormalDerivative
