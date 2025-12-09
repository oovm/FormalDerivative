import FormalDerivative.Algebra.FunctionFieldTraceIntegralityConverse
import FormalDerivative.Algebra.FunctionFieldInfinitySharpLocalBound

/-!
# 经典形式的全函数域 abc（最终装配）

本文件把 `SharpInfinity.mason_sharp_of_trace_integral_both` 写成**经典形式**

`2 − 2g ≤ minDeg(a,b,c) + #S`，

其中 `g` 通过典范次数假设 `deg(𝔇 + E∞) = 2g − 2` 引入（该假设即计划 §2 的 target 2，
需 Riemann–Roch 或等价的典范次数识别）。

同时给出以**逐位置锐局部界**（计划 §1 的 target 1）为假设的版本：

- 有限图：`hint_fin : ∀ z P, ord_P(D z) ≥ −v_P(𝔇)`，经 T5 的逆向桥
  `mem_traceDual_of_placeOrder_ge` 转为迹积分性；
- 倒数图：目前以迹积分性 `htr_inf` 形式给出（其 ⇔ 局部界的逆向桥受塔实例限制，
  见计划 26）。

因此经典全函数域 abc 的全部剩余输入被精确固定为：

1. `hint_fin`：有限图逐位置锐局部界；
2. `htr_inf`：倒数图迹积分性（或等价的倒数图逐位置锐局部界）；
3. `hdeg`：`deg(𝔇 + infinityEinftySharp) = 2g − 2`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

/-- 有限图逐位置锐局部界 ⇒ 迹积分性（T5 逆向桥的展开形式）。 -/
theorem trace_integral_of_placeOrder_ge
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (z : ringOfIntegers F K)
    (hint : ∀ P : FinitePlace F K,
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ)) :
    ∀ b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range := by
  intro b
  have hx := mem_traceDual_of_placeOrder_ge F K hint
  have h := Submodule.mem_traceDual.mp hx
  have hb : algebraMap (ringOfIntegers F K) K b ∈
      (1 : Submodule (ringOfIntegers F K) K) := Submodule.mem_one.mpr ⟨b, rfl⟩
  have := h _ hb
  rwa [Algebra.traceForm_apply] at this

/-- **经典形式（迹积分性版本）**：两图迹积分性 + 典范次数 `deg(𝔇+E∞) = 2g−2`
⇒ `2 − 2g ≤ minDeg + #S`。 -/
theorem mason_classical_of_trace_integral_both
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (htr_fin : ∀ z b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range)
    (htr_inf : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (g : ℤ)
    (hdeg : fullDivisorDegree F K (differentDivisor F K +
      (infinityEinftySharp F K).embDomain Function.Embedding.inr) = 2 * g - 2) :
    2 - 2 * g ≤ minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  have h := SharpInfinity.mason_sharp_of_trace_integral_both F K D hD hDmap
    htr_fin htr_inf ha hb hc hab hW hW0
  rw [hdeg] at h
  linarith

/-- **经典形式（有限图局部界版本）**：有限图逐位置锐局部界 + 倒数图迹积分性
+ 典范次数 ⇒ `2 − 2g ≤ minDeg + #S`。 -/
theorem mason_classical_of_local_bound
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (hint_fin : ∀ (z : ringOfIntegers F K) (P : FinitePlace F K),
      placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ))
    (htr_inf : ∀ z b : InfinityIntegers F K,
      Algebra.trace ↥(infinityChartField F K) K
        (reciprocalDerivation F K D (z : K) * (b : K)) ∈
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)).range)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (g : ℤ)
    (hdeg : fullDivisorDegree F K (differentDivisor F K +
      (infinityEinftySharp F K).embDomain Function.Embedding.inr) = 2 * g - 2) :
    2 - 2 * g ≤ minOrderDegree F K a b c + spreadSupportDegree F K a b c :=
  mason_classical_of_trace_integral_both F K D hD hDmap
    (fun z b => trace_integral_of_placeOrder_ge F K D hD hDmap z (hint_fin z) b)
    htr_inf ha hb hc hab hW hW0 g hdeg

end

end FormalDerivative
