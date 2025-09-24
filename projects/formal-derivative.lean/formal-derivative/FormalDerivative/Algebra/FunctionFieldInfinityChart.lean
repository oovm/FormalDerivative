import FormalDerivative.Algebra.FunctionFieldMonogenicLocal
import FormalDerivative.Algebra.FunctionFieldInfinityDegree
import FormalDerivative.Algebra.FunctionFieldOrder
import FormalDerivative.Algebra.FunctionFieldDerivativeOrder

/-!
# 无穷远图的导数局部界（导子化路线第五块）

一般亏格 Mason–Stothers 装配定理 `mason_conductorized` 的唯一剩余假设 `hinf`
需要无穷远位置处的导数局部界。本文件族在倒数图 `F[Y]`（`Y = X⁻¹`）上镜像
有限位置链条，目标：对无穷远位置 `Q`、给定导子 `D = d/dX` 与无穷远分歧理想
`𝔇' = differentIdeal F[Y] C`（`C = InfinityIntegers F K`），

`ord_Q(D y) ≥ ord_Q(y) − 1 − (v_Q(𝔇') − 2·ord_Q(Y))`。

证明路线：

1. **倒数导子**：`Δ := −X² · D` 满足 `Δ(Y) = 1`、`Δ|_F = 0`，即 `Δ = d/dY`；
2. **坐标变换修正**：`Δ y = −X² · D y` 给出
   `ord_Q(D y) = ord_Q(Δ y) + 2·ord_Q(Y)`；
3. **图表局部界**：对 `Δ` 在 `F[Y][θ']` 单原素假设下镜像第二、三块（后续文件）。

修正项 `−2·ord_Q(Y)` 正是微分 `dX = −Y⁻²·dY` 在无穷远处的贡献。

本文件（Block 5b）建立第 1、2 步的全部基础设施。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-! ## 分式域与正规性 -/

/-- `F[Y]` 的代数等价在 `K` 中的值就是 `aeval Y`。 -/
theorem infinityPolynomialsAlgEquiv_apply_coe (p : Polynomial F) :
    (infinityPolynomialsAlgEquiv F K p : K) = Polynomial.aeval (functionFieldXInv F K) p := by
  have hmem : functionFieldXInv F K ∈ (infinityPolynomials F K : Set K) :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  show (Subalgebra.val (infinityPolynomials F K)
      (Polynomial.aeval ⟨functionFieldXInv F K, hmem⟩ p) : K) = _
  rw [← Polynomial.aeval_algHom_apply (Subalgebra.val (infinityPolynomials F K))
    ⟨functionFieldXInv F K, hmem⟩ p]
  rfl

/-- 图表等价把 `F⟮X⟯` 中的多项式送到 `K` 中的 `aeval Y` 值。 -/
theorem chartEquiv_aeval (p : Polynomial F) :
    ((RatFunc.algEquivOfTranscendental (functionFieldXInv F K)
      (transcendental_functionFieldXInv F K)) (p : F⟮X⟯) : K) =
      Polynomial.aeval (functionFieldXInv F K) p := by
  have h1 : (p : F⟮X⟯) = algebraMap F[X] F⟮X⟯ p := rfl
  rw [h1, RatFunc.algEquivOfTranscendental_algebraMap]
  show (infinityChartField F K).val
      (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F (functionFieldXInv F K)) p) = _
  rw [← Polynomial.aeval_algHom_apply ((infinityChartField F K).val)
    (IntermediateField.AdjoinSimple.gen F (functionFieldXInv F K)) p]
  rfl

/-- 倒数图中间域是仿射环 `F[Y]` 的分式域。

用 `isLocalization_iff` 直接构造：每个 `z ∈ F(Y)` 沿
`RatFunc.algEquivOfTranscendental` 写成 `aeval Y p / aeval Y q`。 -/
instance : IsFractionRing ↥(infinityPolynomials F K) ↥(infinityChartField F K) := by
  classical
  change IsLocalization (nonZeroDivisors ↥(infinityPolynomials F K))
    ↥(infinityChartField F K)
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hyK : (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) y) ≠ 0 := by
      intro h
      exact mem_nonZeroDivisors_iff_ne_zero.mp y.2
        (Subtype.ext (congrArg (fun w : ↥(infinityChartField F K) => (w : K)) h))
    exact isUnit_iff_ne_zero.mpr hyK
  · intro z
    let E : F⟮X⟯ ≃ₐ[F] ↥(infinityChartField F K) :=
      RatFunc.algEquivOfTranscendental (functionFieldXInv F K)
        (transcendental_functionFieldXInv F K)
    obtain ⟨p, q, hq, hr⟩ := IsFractionRing.div_surjective (A := Polynomial F) (E.symm z)
    have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
    have hqK : Polynomial.aeval (functionFieldXInv F K) q ≠ 0 := by
      intro h
      have h2 : (E (q : F⟮X⟯) : K) = 0 := by
        rw [chartEquiv_aeval F K q, h]
      have h3 : E (q : F⟮X⟯) = (0 : ↥(infinityChartField F K)) := Subtype.ext h2
      rw [← map_zero E] at h3
      exact hq0 ((IsFractionRing.injective (Polynomial F) (RatFunc F)).eq_iff.mp
        (by simpa using E.injective h3))
    refine ⟨⟨infinityPolynomialsAlgEquiv F K p,
      ⟨infinityPolynomialsAlgEquiv F K q, mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩⟩, ?_⟩
    · intro h
      exact hq0 ((infinityPolynomialsAlgEquiv F K).injective (by simpa using h))
    · have hz : (z : K) = Polynomial.aeval (functionFieldXInv F K) p /
          Polynomial.aeval (functionFieldXInv F K) q := by
        have h1 : (z : K) = (E (E.symm z) : K) := by rw [E.apply_symm_apply]
        rw [h1, ← hr, map_div₀]
        show ((E (p : F⟮X⟯) : ↥(infinityChartField F K)) : K) /
            ((E (q : F⟮X⟯) : ↥(infinityChartField F K)) : K) = _
        rw [chartEquiv_aeval F K p, chartEquiv_aeval F K q]
      have h2 : (infinityPolynomialsAlgEquiv F K p : K) =
          Polynomial.aeval (functionFieldXInv F K) p :=
        infinityPolynomialsAlgEquiv_apply_coe F K p
      have h3 : (infinityPolynomialsAlgEquiv F K q : K) =
          Polynomial.aeval (functionFieldXInv F K) q :=
        infinityPolynomialsAlgEquiv_apply_coe F K q
      refine Subtype.ext ?_
      show (z : K) * (infinityPolynomialsAlgEquiv F K q : K) =
          (infinityPolynomialsAlgEquiv F K p : K)
      rw [hz, h2, h3]
      field_simp [hqK]
  · intro x y hxy
    refine ⟨⟨1, one_mem _⟩, ?_⟩
    have h : x = y := Subtype.ext (by simpa using hxy)
    simp [h]

/-- 倒数仿射环是唯一分解整环（`F[Y] ≅ F[X]`）。 -/
theorem infinityPolynomials_uniqueFactorizationMonoid :
    UniqueFactorizationMonoid ↥(infinityPolynomials F K) :=
  Transcendental.uniqueFactorizationMonoid_adjoin (transcendental_functionFieldXInv F K)

/-- 倒数仿射环是整闭整环（唯一分解环）。 -/
instance : IsIntegrallyClosed ↥(infinityPolynomials F K) := by
  haveI : UniqueFactorizationMonoid ↥(infinityPolynomials F K) :=
    infinityPolynomials_uniqueFactorizationMonoid F K
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

/-- 平凡标量塔 `F[Y] → F[Y] → C`：`algebraMap F[Y] F[Y]` 取恒等。 -/
instance : IsScalarTower ↥(infinityPolynomials F K) ↥(infinityPolynomials F K)
    (InfinityIntegers F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- 平凡标量塔 `F[Y] → F[Y] → K`：`algebraMap F[Y] F[Y]` 取恒等。 -/
instance : IsScalarTower ↥(infinityPolynomials F K) ↥(infinityPolynomials F K) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-! ## 倒数导子 `Δ = −X² · D` -/

/-- 倒数图导子：`Δ := −X² · D`，其中 `X` 是标准坐标在 `K` 中的像。
当 `D = d/dX` 时 `Δ = d/dY`（`Y = X⁻¹`）。 -/
noncomputable def reciprocalDerivation (D : K → K) : K → K :=
  fun y => -(functionFieldX F K) ^ 2 * D y

/-- 给定导子的倒数导子仍是导子（常倍数保持导子性）。 -/
theorem isDerivation_reciprocalDerivation (D : K → K) (hD : IsDerivation D) :
    IsDerivation (reciprocalDerivation F K D) :=
  IsDerivation.const_mul D hD _

/-- 倒数导子的定义展开。 -/
theorem reciprocalDerivation_apply (D : K → K) (y : K) :
    reciprocalDerivation F K D y = -(functionFieldX F K) ^ 2 * D y := rfl

/-- `Δ(X) = −X²`：倒数导子作用在标准坐标上。 -/
theorem reciprocalDerivation_X (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative) :
    reciprocalDerivation F K D (functionFieldX F K) = -(functionFieldX F K) ^ 2 := by
  have hDX : D (functionFieldX F K) = 1 := by
    show D (algebraMap F⟮X⟯ K RatFunc.X) = 1
    rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K Polynomial.X,
      hDmap, Polynomial.derivative_X, map_one]
  rw [reciprocalDerivation_apply, hDX, mul_one]

/-- `Δ(Y) = 1`：倒数导子把 `Y = X⁻¹` 送到 `1`，即 `Δ = d/dY`。 -/
theorem reciprocalDerivation_XInv (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative) :
    reciprocalDerivation F K D (functionFieldXInv F K) = 1 := by
  have hDX : D (functionFieldX F K) = 1 := by
    show D (algebraMap F⟮X⟯ K RatFunc.X) = 1
    rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K Polynomial.X,
      hDmap, Polynomial.derivative_X, map_one]
  have hDY : D (functionFieldXInv F K) = -((functionFieldX F K) ^ 2)⁻¹ := by
    show D ((functionFieldX F K)⁻¹) = _
    rw [← one_div, IsDerivation.map_div D hD one_ne_zero (functionFieldX_ne_zero F K),
      hD.map_one, hDX]
    ring
  rw [reciprocalDerivation_apply, hDY]
  field_simp [functionFieldX_ne_zero F K]

/-- `Δ` 消灭常数域元素（经 `F[X]` 的常数多项式）。 -/
theorem reciprocalDerivation_C (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (a : F) :
    reciprocalDerivation F K D (algebraMap F K a) = 0 := by
  have hF : algebraMap F F⟮X⟯ a = algebraMap F[X] F⟮X⟯ (Polynomial.C a) :=
    (RatFunc.algebraMap_C a).symm
  have hDa : D (algebraMap F K a) = 0 := by
    rw [IsScalarTower.algebraMap_apply F F⟮X⟯ K a, hF,
      ← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K (Polynomial.C a), hDmap,
      Polynomial.derivative_C, map_zero]
  rw [reciprocalDerivation_apply, hDa, mul_zero]

/-! ## 图表坐标导子 `derivY` -/

/-- `F[Y]` 上的标准求导（沿 `infinityPolynomialsAlgEquiv` 从 `Polynomial F` 搬运）：
`derivY r = e (e.symm r)'`。它是倒数导子 `Δ = −X² · d/dX` 限制到 `F[Y]` 上的像：
`Δ(Y) = 1`，故 `Δ` 正是 `d/dY` 坐标下的标准求导。 -/
noncomputable def infinityChartDerivative (r : ↥(infinityPolynomials F K)) :
    ↥(infinityPolynomials F K) :=
  infinityPolynomialsAlgEquiv F K
    ((infinityPolynomialsAlgEquiv F K).symm r).derivative

/-- `infinityChartDerivative` 是加法导子。 -/
theorem isDerivation_infinityChartDerivative :
    IsDerivation (infinityChartDerivative F K) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x y
    have h1 : (infinityPolynomialsAlgEquiv F K).symm (x + y) =
        (infinityPolynomialsAlgEquiv F K).symm x +
          (infinityPolynomialsAlgEquiv F K).symm y :=
      ((infinityPolynomialsAlgEquiv F K).symm).map_add x y
    unfold infinityChartDerivative
    rw [h1, Polynomial.derivative_add, map_add]
  · intro x y
    have h1 : (infinityPolynomialsAlgEquiv F K).symm (x * y) =
        (infinityPolynomialsAlgEquiv F K).symm x *
          (infinityPolynomialsAlgEquiv F K).symm y :=
      ((infinityPolynomialsAlgEquiv F K).symm).map_mul x y
    unfold infinityChartDerivative
    rw [h1, Polynomial.derivative_mul]
    rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- `infinityChartDerivative` 作用在生成元 `Y` 上：`derivY Y = 1`。 -/
theorem infinityChartDerivative_XInv :
    infinityChartDerivative F K (infinityChartX F K) = 1 := by
  classical
  have h1 : (infinityPolynomialsAlgEquiv F K).symm (infinityChartX F K) =
      Polynomial.X := by
    rw [infinityChartX, AlgEquiv.symm_apply_apply]
  unfold infinityChartDerivative
  rw [h1, Polynomial.derivative_X, map_one]

/-- `infinityChartDerivative` 消灭常数。 -/
theorem infinityChartDerivative_C (a : F) :
    infinityChartDerivative F K
      (algebraMap F ↥(infinityPolynomials F K) a) = 0 := by
  classical
  have h1 : (infinityPolynomialsAlgEquiv F K).symm
      (algebraMap F ↥(infinityPolynomials F K) a) = Polynomial.C a := by
    apply (infinityPolynomialsAlgEquiv F K).injective
    rw [AlgEquiv.apply_symm_apply]
    unfold infinityPolynomialsAlgEquiv
    rw [Polynomial.algEquivOfTranscendental_apply, Polynomial.aeval_C]
  unfold infinityChartDerivative
  rw [h1, Polynomial.derivative_C, map_zero]

/-- **倒数导子在 `F[Y]` 上的作用**：`Δ (aeval Y p) = aeval Y p'`，即 `Δ` 限制到
`infinityPolynomials` 上就是搬运的标准求导 `infinityChartDerivative`。 -/
theorem reciprocalDerivation_algebraMap (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (r : ↥(infinityPolynomials F K)) :
    reciprocalDerivation F K D (algebraMap ↥(infinityPolynomials F K) K r) =
      algebraMap ↥(infinityPolynomials F K) K (infinityChartDerivative F K r) := by
  classical
  obtain ⟨p, rfl⟩ := (infinityPolynomialsAlgEquiv F K).surjective r
  have hΔ : IsDerivation (reciprocalDerivation F K D) :=
    isDerivation_reciprocalDerivation F K D hD
  have hΔY : reciprocalDerivation F K D (functionFieldXInv F K) = 1 :=
    reciprocalDerivation_XInv F K D hD hDmap
  have hΔC : ∀ a : F, reciprocalDerivation F K D (algebraMap F K a) = 0 :=
    reciprocalDerivation_C F K D hD hDmap
  have hmain : reciprocalDerivation F K D
      (Polynomial.aeval (functionFieldXInv F K) p) =
      Polynomial.aeval (functionFieldXInv F K) p.derivative := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
        rw [Polynomial.aeval_add, hΔ.map_add, ihp, ihq, Polynomial.derivative_add,
          Polynomial.aeval_add]
    | monomial n a =>
        rw [Polynomial.aeval_monomial, hΔ.map_mul, hΔC, zero_mul, hΔ.map_pow, hΔY, mul_one,
          Polynomial.derivative_monomial, Polynomial.aeval_monomial]
        push_cast
        ring
  unfold infinityChartDerivative
  rw [AlgEquiv.symm_apply_apply]
  change (reciprocalDerivation F K D (infinityPolynomialsAlgEquiv F K p : K)) =
      (infinityPolynomialsAlgEquiv F K p.derivative : K)
  rw [infinityPolynomialsAlgEquiv_apply_coe F K p, hmain,
    infinityPolynomialsAlgEquiv_apply_coe F K p.derivative]

/-! ## 无穷远位置的阶换算 -/

/-- `ord_Q(x) ≥ 0 ↔ Q.valuation x ≤ 1`（`x ≠ 0`）。 -/
theorem infinityOrder_nonneg_iff_valuation_le_one (Q : InfinityPlace F K) {x : K}
    (hx : x ≠ 0) : (0 : ℤ) ≤ infinityOrder F K Q x ↔ Q.valuation K x ≤ 1 := by
  have hv : Q.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hexp : Q.valuation K x = WithZero.exp (-(infinityOrder F K Q x)) := by
    rw [infinityOrder, neg_neg, WithZero.exp_log hv]
  constructor
  · intro h
    rw [hexp, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (neg_nonpos.mpr h)
  · intro h
    rw [hexp, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    exact neg_nonpos.mp h

/-- 每个无穷远位置存在阶为一的整数环元素（一致化因子）。 -/
theorem exists_uniformizer_infinity (Q : InfinityPlace F K) :
    ∃ t : InfinityIntegers F K, infinityOrder F K Q (t : K) = 1 := by
  obtain ⟨π, hπ⟩ := Q.intValuation_exists_uniformizer
  refine ⟨π, ?_⟩
  have h2 : Q.valuation K (π : K) = Q.intValuation π := Q.valuation_of_algebraMap π
  rw [infinityOrder, h2, hπ, WithZero.log_exp, neg_neg]

/-- 无穷远位置处幂的阶：`ord_Q (x ^ n) = n * ord_Q x`（`x ≠ 0`）。 -/
theorem infinityOrder_pow (Q : InfinityPlace F K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    infinityOrder F K Q (x ^ n) = (n : ℤ) * infinityOrder F K Q x := by
  induction n with
  | zero => rw [pow_zero]; simp [infinityOrder_one]
  | succ n ih =>
    rw [pow_succ, infinityOrder_mul F K Q (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

/-- **坐标变换换算**：`ord_Q(Δ y) = ord_Q(D y) − 2·ord_Q(Y)`，其中 `Δ = −X²·D`。 -/
theorem infinityOrder_reciprocalDerivation (D : K → K) (hD : IsDerivation D)
    (Q : InfinityPlace F K) {y : K} (hy : y ≠ 0) (hDy : D y ≠ 0) :
    infinityOrder F K Q (reciprocalDerivation F K D y) =
      infinityOrder F K Q (D y) - 2 * infinityOrder F K Q (functionFieldXInv F K) := by
  have hX2 : -(functionFieldX F K) ^ 2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (functionFieldX_ne_zero F K))
  have hXinv : functionFieldX F K = (functionFieldXInv F K)⁻¹ := by
    show functionFieldX F K = (functionFieldX F K)⁻¹⁻¹
    rw [inv_inv]
  have hordX : infinityOrder F K Q (functionFieldX F K) =
      -infinityOrder F K Q (functionFieldXInv F K) := by
    rw [hXinv, infinityOrder_inv]
  rw [reciprocalDerivation_apply,
    infinityOrder_mul F K Q hX2 hDy, infinityOrder_neg,
    infinityOrder_pow F K Q (functionFieldX_ne_zero F K) 2, hordX]
  ring

end

end FormalDerivative
