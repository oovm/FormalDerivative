import FormalDerivative.Algebra.FunctionFieldMasonUnconditional
import FormalDerivative.Algebra.FunctionFieldClassicalRatFunc

/-!
# 有理函数域上的无条件 Mason 回归与 `hdeg` 的精确 Riemann–Hurwitz 归约

本文件交付两件事：

## (A) `K = F(X)` 上的无条件经典 Mason

`mason_classical_ratFunc_unconditional`：对任意加法导子 `D : F⟮X⟯ → F⟮X⟯`（只要求它在
多项式上等于通常导数），以及满足 `a + b = c`、`W = c·Da − a·Dc ≠ 0` 的
`a b c W : F⟮X⟯`，

`2 ≤ minOrderDegree + spreadSupportDegree`。

证明直接把 `mason_classical_unconditional`（`FunctionFieldMasonUnconditional`）的
`g` 取 `0`，典范次数输入用 `K = F(X)` 上的
`fullDivisorDegree_different_add_infinitySharp_ratFunc`（其值为 `2·0 − 2 = −2`）。
因此本定理**不再残留任何 `hdeg` 或 Kähler 零化假设**。

## (B) `hdeg` 的精确归约（按项目现有除子约定）

先记录本项目「两图除子」的约定，附录中给出处：

* 位置集 `Place F K = FinitePlace F K ⊕ InfinityPlace F K`
  （`FunctionFieldComplete.Place`）；
* 次数 `fullDivisorDegree F K D = ∑_P D P · (placeDegreeFull F K P : ℤ)`，其中
  `placeDegreeFull (inl P) = placeDegree F K P`、
  `placeDegreeFull (inr Q) = infinityDegree F K Q`
  （`FunctionFieldComplete.fullDivisorDegree`）；
* `differentDivisor F K`：有限位置 `P ↦ differentExponent F K P`（`P` 在
  `differentIdeal F[X] (ringOfIntegers F K)` 中的重数），无穷远位置恒取 `0`
  （`FunctionFieldDifferentDivisor.differentDivisor`）。即它**只含有限图的发散**；
* `infinityEinftySharp F K`：对 `(Y)` 之上的无穷远位置 `Q`
  （`Y = infinityChartX F K`，即 `X⁻¹`，条件是
  `Q.asIdeal ∈ (Ideal.span {Y}).primesOver (InfinityIntegers F K)`）取
  `infinityDifferentExponent F K Q − 2·infinityOrder F K Q Y`，其余位置取 `0`
  （`FunctionFieldSharpMason.infinityEinftySharp`）。即
  `E∞ = 𝔇_∞ − 2·div(Y)`，其中 `𝔇_∞` 是倒数图 `F[Y]` 上的发散部分；
* `embDomain Function.Embedding.inr` 把 `InfinityPlace →₀ ℤ` 的除子嵌入到
  `Place = FinitePlace ⊕ InfinityPlace`，有限坐标处取 `0`。因为
  `placeDegreeFull (inr Q) = infinityDegree Q`，所以
  `fullDivisorDegree (D.embDomain inr) = infinityDivisorDegree D`
  （本文件的 `fullDivisorDegree_embDomain_inr`）。

`E∞` 中 `−2·ord_Q(Y)` 这一项的次数贡献是**精确的 `−2·[K : F(X)]`**：
`Y` 的无穷远图主除子次数由
`infinityPrincipalDivisorDegree_functionFieldXInv`（配合
`finrank_infinityChartField_eq`）给出
`∑_Q ord_Q(Y)·deg Q = [K : F(X)]`，因此整个 `−2·div(Y)` 项贡献
`−2·[K : F(X)]`（本文件的
`fullDivisorDegree_infinityPrincipalDivisorFinsupp_functionFieldXInv`）。

由此 `deg(𝔇_fin + E∞) = deg 𝔇_fin + deg 𝔇_∞ − 2r`（`r = [K : F(X)]`），而
Riemann–Hurwitz 在本项目的分解下正是

`deg 𝔇_fin + deg 𝔇_∞ = 2g − 2 + 2r`，

即 `deg 𝔇_fin + deg E∞ + 2r = 2g − 2 + 2r`。本文件把它作为
`hdeg_of_riemannHurwitz`（单条、精确的 RH 输入）以及
`fullDivisorDegree_different_add_infinitySharp_eq_iff`（与 `hdeg` 的等价形式）。

注意：任务示例中的两分拆 `hdeg_of_riemannHurwitz_split` 取
`deg 𝔇_fin = 2g − 2 + 2r` 且 `deg E∞ = −2r`；后者等价于额外假设
`deg 𝔇_∞ = 0`（即 `X = ∞` 处无发散）。它在数学上弱于一般 RH，但对
`K = F(X)` 这类情形（以及一切在无穷远不分歧的覆盖）成立；一般情形应使用
`hdeg_of_riemannHurwitz`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-! ## (A) `K = F(X)` 上的无条件经典 Mason -/

section RatFuncRegression

variable (F : Type*) [Field F]

/-- **有理函数域上的无条件经典 Mason**：对任意加法导子 `D : F⟮X⟯ → F⟮X⟯`
（仅需在多项式上与形式导数一致）与满足 `a + b = c`、`W = c·Da − a·Dc ≠ 0`
的 `a b c W`，有 `2 ≤ minDeg(a,b,c) + #S`。

证明把 `mason_classical_unconditional` 的 `g` 取 `0`，典范次数输入用
`fullDivisorDegree_different_add_infinitySharp_ratFunc`（其值正是 `2·0 − 2`）。 -/
theorem mason_classical_ratFunc_unconditional
    (D : F⟮X⟯ → F⟮X⟯) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] F⟮X⟯ x) = algebraMap F[X] F⟮X⟯ x.derivative)
    {a b c W : F⟮X⟯} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) :
    2 ≤ minOrderDegree F F⟮X⟯ a b c + spreadSupportDegree F F⟮X⟯ a b c := by
  have h := mason_classical_of_canonical_degree (F := F) (K := F⟮X⟯) D hD hDmap
    ha hb hc hab hW hW0 0
    (fullDivisorDegree_different_add_infinitySharp_ratFunc F)
  simpa using h

end RatFuncRegression

/-! ## (B) `hdeg` 的精确归约 -/

section HdegReduction

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 无穷远除子经 `embDomain inr` 嵌入完整位置集后，`fullDivisorDegree` 等于
`infinityDivisorDegree`。这是两图索引方式的基本换算。 -/
theorem fullDivisorDegree_embDomain_inr (D : InfinityPlace F K →₀ ℤ) :
    fullDivisorDegree F K (D.embDomain Function.Embedding.inr) =
      infinityDivisorDegree F K D := by
  rw [fullDivisorDegree, infinityDivisorDegree, Finsupp.sum_embDomain]
  rfl

/-- **`Y = X⁻¹` 的无穷远主除子次数贡献**：`Y` 的无穷远图主除子的
`fullDivisorDegree` 恰为 `[K : F(X)]`。因此 `E∞` 中的 `−2·ord_Q(Y)` 项
总贡献为 `−2·[K : F(X)]`。 -/
theorem fullDivisorDegree_infinityPrincipalDivisorFinsupp_functionFieldXInv :
    fullDivisorDegree F K
        ((infinityPrincipalDivisorFinsupp F K (functionFieldXInv F K)).embDomain
          Function.Embedding.inr) =
      (Module.finrank F⟮X⟯ K : ℤ) := by
  rw [fullDivisorDegree_embDomain_inr]
  rw [show infinityDivisorDegree F K
        (infinityPrincipalDivisorFinsupp F K (functionFieldXInv F K)) =
      infinityPrincipalDivisorDegree F K (functionFieldXInv F K) from rfl]
  rw [infinityPrincipalDivisorDegree_functionFieldXInv, finrank_infinityChartField_eq]

/-- **`hdeg` 的精确 Riemann–Hurwitz 归约（一般形式）**：

若 Riemann–Hurwitz 写作 `deg 𝔇_fin + deg 𝔇_∞ = 2g − 2 + 2r`（`r = [K : F(X)]`），
而 `deg 𝔇_∞ = deg E∞ + 2r`（`E∞ = 𝔇_∞ − 2·div(Y)` 的 `−2r` 贡献已在
`fullDivisorDegree_infinityPrincipalDivisorFinsupp_functionFieldXInv` 定死），
则等价的输入是

`deg 𝔇_fin + deg E∞ + 2r = 2g − 2 + 2r`。

这里把该恒等式作为唯一假设 `hRH`，推出 `deg(𝔇 + E∞) = 2g − 2`。 -/
theorem hdeg_of_riemannHurwitz
    (g : ℤ)
    (hRH : fullDivisorDegree F K (differentDivisor F K) +
        fullDivisorDegree F K ((infinityEinftySharp F K).embDomain Function.Embedding.inr) +
        2 * (Module.finrank F⟮X⟯ K : ℤ) =
      2 * g - 2 + 2 * (Module.finrank F⟮X⟯ K : ℤ)) :
    fullDivisorDegree F K (differentDivisor F K +
        (infinityEinftySharp F K).embDomain Function.Embedding.inr) = 2 * g - 2 := by
  rw [fullDivisorDegree_add]
  linarith

/-- **`hdeg` 与精确 RH 形式的等价**：`deg(𝔇 + E∞) = 2g − 2` 当且仅当
`deg 𝔇_fin + deg E∞ + 2r = 2g − 2 + 2r`（`r = [K : F(X)]`）。 -/
theorem fullDivisorDegree_different_add_infinitySharp_eq_iff (g : ℤ) :
    (fullDivisorDegree F K (differentDivisor F K +
        (infinityEinftySharp F K).embDomain Function.Embedding.inr) = 2 * g - 2) ↔
      (fullDivisorDegree F K (differentDivisor F K) +
        fullDivisorDegree F K ((infinityEinftySharp F K).embDomain Function.Embedding.inr) +
        2 * (Module.finrank F⟮X⟯ K : ℤ) =
      2 * g - 2 + 2 * (Module.finrank F⟮X⟯ K : ℤ)) := by
  rw [fullDivisorDegree_add]
  constructor <;> intro h <;> linarith

/-- **`hdeg` 的两分拆归约**：把 RH 拆成
`deg 𝔇_fin = 2g − 2 + 2r` 与 `deg E∞ = −2r` 两条。

注意第二条等价于额外假设 `deg 𝔇_∞ = 0`（`X = ∞` 处无发散），因此该分拆
弱于一般 RH；一般情形用 `hdeg_of_riemannHurwitz`。 -/
theorem hdeg_of_riemannHurwitz_split
    (g : ℤ)
    (hfin : fullDivisorDegree F K (differentDivisor F K) =
      2 * g - 2 + 2 * (Module.finrank F⟮X⟯ K : ℤ))
    (hinf : fullDivisorDegree F K
        ((infinityEinftySharp F K).embDomain Function.Embedding.inr) =
      -(2 * (Module.finrank F⟮X⟯ K : ℤ))) :
    fullDivisorDegree F K (differentDivisor F K +
        (infinityEinftySharp F K).embDomain Function.Embedding.inr) = 2 * g - 2 := by
  rw [fullDivisorDegree_add, hfin, hinf]
  ring

end HdegReduction

end

end FormalDerivative
