import FormalDerivative.Algebra.FunctionFieldMasonUnconditional
import FormalDerivative.Algebra.FunctionFieldMasonRatFuncUnconditional
import FormalDerivative.Algebra.FunctionFieldDiscriminantDegree
import FormalDerivative.Algebra.FunctionFieldInfinityZeroPart
import FormalDerivative.Algebra.FunctionFieldTwoChartH1
import FormalDerivative.Algebra.FunctionFieldTwoChartEulerFormula
import FormalDerivative.Algebra.FunctionFieldDiscriminantSmithRelation

/-!
# 从 Smith 指数和 Euler 特征装配典范次数

本文件只做次数算术。输入 `S` 是两图过渡矩阵在 `Y=0` 的底赋值指数和，
并显式给出 Euler 公式 `χ=r-S` 与判别式公式 `d₀+δ∞⁰=2S`。
这里不假定任何 `deg E=2g-2`，也不把该等式改名为主定理参数。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- `E∞=𝔇∞⁰-2div⁰(Y)` 的总次数等于 `δ∞⁰-2r`。 -/
theorem fullDivisorDegree_infinityEinftySharp_eq_zeroPart
    (δ : ℤ) (hδ : infinityDivisorDegree F K (infinityDifferentZeroPart F K) = δ) :
    fullDivisorDegree F K ((infinityEinftySharp F K).embDomain
      (Function.Embedding.inr : InfinityPlace F K ↪ Place F K)) =
      δ - 2 * (Module.finrank F⟮X⟯ K : ℤ) := by
  have hemb : (infinityDifferentZeroPart F K - 2 • infinityPrincipalZeroPart F K).embDomain
      (Function.Embedding.inr : InfinityPlace F K ↪ Place F K) =
      (infinityDifferentZeroPart F K).embDomain Function.Embedding.inr -
        2 • (infinityPrincipalZeroPart F K).embDomain Function.Embedding.inr := by
    ext P
    simp only [Finsupp.embDomain_apply, Finsupp.sub_apply, Finsupp.smul_apply]
    split <;> ring
  let D0 : Place F K →₀ ℤ :=
    (infinityDifferentZeroPart F K).embDomain Function.Embedding.inr
  let P0 : Place F K →₀ ℤ :=
    (infinityPrincipalZeroPart F K).embDomain Function.Embedding.inr
  rw [infinityEinftySharp_eq_differentZeroPart_sub, hemb]
  change fullDivisorDegree F K (D0 - 2 • P0) = _
  have htwo : 2 • P0 = P0 + P0 := by
    ext Q
    simp [two_smul]
  rw [htwo]
  rw [show D0 - (P0 + P0) = D0 + (-P0) + (-P0) by abel]
  rw [fullDivisorDegree_add, fullDivisorDegree_add, fullDivisorDegree_neg,
    show fullDivisorDegree F K D0 = infinityDivisorDegree F K
      (infinityDifferentZeroPart F K) from fullDivisorDegree_embDomain_inr F K _,
    show fullDivisorDegree F K P0 = infinityDivisorDegree F K
      (infinityPrincipalZeroPart F K) from fullDivisorDegree_embDomain_inr F K _,
    hδ, infinityDivisorDegree_principalZeroPart]
  ring

/-- **条件式次数算术核心**：两条 Smith 桥蕴含典范次数等于 `2g_a-2`。

参数 `S`、`χ`、`d₀`、`δ` 都是局部代数量；没有任何典范次数假设。
后续只需把已证的 Euler 与判别式恒等式代入。 -/
theorem canonicalDegree_eq_two_mul_genus_sub_two_of_smith
    (r S d₀ δ : ℤ)
    (hr : r = (Module.finrank F⟮X⟯ K : ℤ))
    (hχ : twoChartChi F K = r - S)
    (hd₀ : fullDivisorDegree F K (differentDivisor F K) = d₀)
    (hδ : infinityDivisorDegree F K (infinityDifferentZeroPart F K) = δ)
    (hdisc : d₀ + δ = 2 * S) :
    fullDivisorDegree F K (differentDivisor F K +
      (infinityEinftySharp F K).embDomain Function.Embedding.inr) =
      2 * twoChartArithmeticGenus F K - 2 := by
  rw [fullDivisorDegree_add, hd₀,
    fullDivisorDegree_infinityEinftySharp_eq_zeroPart F K δ hδ]
  unfold twoChartArithmeticGenus
  rw [hχ]
  rw [hr] at *
  linarith

/-- **条件式经典 Mason 装配**：把 Smith 次数算术传入无条件锐 Mason。
此定理仍显式接收两条代数桥，不接收 `hdeg`。 -/
theorem mason_classical_of_smith
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (r S d₀ δ : ℤ)
    (hr : r = (Module.finrank F⟮X⟯ K : ℤ))
    (hχ : twoChartChi F K = r - S)
    (hd₀ : fullDivisorDegree F K (differentDivisor F K) = d₀)
    (hδ : infinityDivisorDegree F K (infinityDifferentZeroPart F K) = δ)
    (hdisc : d₀ + δ = 2 * S) :
    2 - 2 * twoChartArithmeticGenus F K ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  exact mason_classical_of_canonical_degree F K D hD hDmap ha hb hc hab hW hW0
    (twoChartArithmeticGenus F K)
    (canonicalDegree_eq_two_mul_genus_sub_two_of_smith F K r S d₀ δ hr hχ hd₀ hδ hdisc)

/-- 给定判别式桥 `d₀+δ=2S`，其余 Euler 与秩前提均由已证结果填入。 -/
theorem canonicalDegree_eq_two_mul_genus_sub_two_of_discriminant
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
    (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))
    (d₀ δ S : ℤ)
    (hd₀ : fullDivisorDegree F K (differentDivisor F K) = d₀)
    (hδ : infinityDivisorDegree F K (infinityDifferentZeroPart F K) = δ)
    (hS : S = (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
      (Fintype.card ι * twoChartTransitionN F K ι b0 bInf : ℤ))
    (hdisc : d₀ + δ = 2 * S) :
    fullDivisorDegree F K (differentDivisor F K +
      (infinityEinftySharp F K).embDomain Function.Embedding.inr) =
      2 * twoChartArithmeticGenus F K - 2 := by
  have hr : (Fintype.card ι : ℤ) = (Module.finrank F⟮X⟯ K : ℤ) := by
    exact_mod_cast (Module.finrank_eq_card_basis (basisBase F K ι b0)).symm
  exact canonicalDegree_eq_two_mul_genus_sub_two_of_smith F K
    (Fintype.card ι) S d₀ δ hr
    (TwoChartEulerFormula.twoChartChi_eq_card_sub_smithSum F K b0 bInf S hS) hd₀ hδ hdisc

/-- 对应的无条件锐 Mason 经典形式，只缺判别式桥 `d₀+δ=2S`。 -/
theorem mason_classical_of_discriminant
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
    (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))
    (d₀ δ S : ℤ)
    (hd₀ : fullDivisorDegree F K (differentDivisor F K) = d₀)
    (hδ : infinityDivisorDegree F K (infinityDifferentZeroPart F K) = δ)
    (hS : S = (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
      (Fintype.card ι * twoChartTransitionN F K ι b0 bInf : ℤ))
    (hdisc : d₀ + δ = 2 * S) :
    2 - 2 * twoChartArithmeticGenus F K ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  exact mason_classical_of_canonical_degree F K D hD hDmap ha hb hc hab hW hW0
    (twoChartArithmeticGenus F K)
    (canonicalDegree_eq_two_mul_genus_sub_two_of_discriminant F K
      b0 bInf d₀ δ S hd₀ hδ hS hdisc)

/-- **无条件典范次数定理**：`deg(𝔇+E∞)=2g_a−2`。
两张整基是可构造的坐标选择，不是额外几何假设。 -/
theorem canonicalDegree_eq_two_mul_genus_sub_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
    (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K)) :
    fullDivisorDegree F K (differentDivisor F K +
      (infinityEinftySharp F K).embDomain Function.Embedding.inr) =
      2 * twoChartArithmeticGenus F K - 2 := by
  let d₀ : ℤ := fullDivisorDegree F K (differentDivisor F K)
  let δ : ℤ := infinityDivisorDegree F K (infinityDifferentZeroPart F K)
  let S : ℤ := (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
    (Fintype.card ι * twoChartTransitionN F K ι b0 bInf : ℤ)
  exact canonicalDegree_eq_two_mul_genus_sub_two_of_discriminant F K
    b0 bInf d₀ δ S rfl rfl rfl
    (twoChart_discriminant_zeroPart_eq_two_mul_smithSum F K b0 bInf
      d₀ δ S
      (twoChart_discriminant_d0_eq_fullDivisorDegree F K b0).symm
      rfl rfl)

/-- **全函数域 abc 的最终经典形式**：无 `hdeg`、`hRH`、典范次数或整基参数。 -/
theorem mason_classical_unconditional
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0) :
    2 - 2 * twoChartArithmeticGenus F K ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  let r0 : ℕ := Module.finrank F[X] (ringOfIntegers F K)
  let r : ℕ := Module.finrank F⟮X⟯ K
  have hr0 : r0 = r := by
    exact (IsFractionRing.finrank_eq F[X] F⟮X⟯ (ringOfIntegers F K) K).symm
  let e0 : Fin r0 ≃ Fin r := finCongr hr0
  let b0 := (Module.finBasis F[X] (ringOfIntegers F K)).reindex e0
  have hrInf : Module.finrank ↥(infinityPolynomials F K) (InfinityIntegers F K) = r := by
    have h := IsFractionRing.finrank_eq ↥(infinityPolynomials F K)
      ↥(infinityChartField F K) (InfinityIntegers F K) K
    have h' : Module.finrank ↥(infinityChartField F K) K = r :=
      finrank_infinityChartField_eq F K
    exact h.symm.trans h'
  let e : Fin (Module.finrank ↥(infinityPolynomials F K) (InfinityIntegers F K)) ≃ Fin r :=
    finCongr hrInf
  let bInf0 := Module.finBasis ↥(infinityPolynomials F K) (InfinityIntegers F K)
  let bInf : Module.Basis (Fin r) ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    bInf0.reindex e
  exact mason_classical_of_canonical_degree F K D hD hDmap ha hb hc hab hW hW0
    (twoChartArithmeticGenus F K)
    (canonicalDegree_eq_two_mul_genus_sub_two F K b0 bInf)

/-- `K=F(X)` 上新亏格定义的典范次数回归：两边都是 `−2`。 -/
theorem canonicalDegree_ratFunc :
    fullDivisorDegree F (RatFunc F) (differentDivisor F (RatFunc F) +
      (infinityEinftySharp F (RatFunc F)).embDomain Function.Embedding.inr) =
      2 * twoChartArithmeticGenus F (RatFunc F) - 2 := by
  rw [fullDivisorDegree_different_add_infinitySharp_ratFunc F,
    twoChartArithmeticGenus_ratFunc]

/-- `K=F(X)` 上的无条件经典 Mason 回归，使用独立两图算术亏格。 -/
theorem mason_classical_ratFunc_of_twoChartGenus {a b c W : RatFunc F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * ratFuncDerivative (F := F) a -
      a * ratFuncDerivative (F := F) c)
    (hW0 : W ≠ 0) :
    2 - 2 * twoChartArithmeticGenus F (RatFunc F) ≤
      minOrderDegree F (RatFunc F) a b c + spreadSupportDegree F (RatFunc F) a b c := by
  exact mason_classical_unconditional F (RatFunc F)
    (ratFuncDerivative (F := F)) (ratFuncDerivative_isDerivation F)
    (ratFuncDerivative_algebraMap F) ha hb hc hab hW hW0

#print axioms canonicalDegree_ratFunc
#print axioms mason_classical_ratFunc_of_twoChartGenus
#print axioms canonicalDegree_eq_two_mul_genus_sub_two_of_smith
#print axioms mason_classical_of_smith
#print axioms canonicalDegree_eq_two_mul_genus_sub_two_of_discriminant
#print axioms mason_classical_of_discriminant
#print axioms canonicalDegree_eq_two_mul_genus_sub_two
#print axioms mason_classical_unconditional

end

end FormalDerivative
