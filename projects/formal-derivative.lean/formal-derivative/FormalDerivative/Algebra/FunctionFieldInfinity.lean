import FormalDerivative.Algebra.FunctionFieldPlace

/-!
# 函数域的无穷远位置（reciprocal 图）

设 `K / F(X)` 是有限可分函数域。本文件在仿射图 `F[X]` 之外建立
第二个图 `F[X⁻¹]`：把 `X⁻¹` 在 `K` 中的像记作 `y`，取 `F[y]` 在 `K`
中的整闭包，其在 `(y)` 之上的 height-one 素理想就是 `K` 的无穷远位置。

与 `FunctionFieldPlace.lean` 中有限位置的处理平行，本文件给出

* `InfinityIntegers`：无穷远图上的整数环（Dedekind 域）；
* `InfinitePlace`：`(y)` 之上的 height-one 素理想；
* 无穷远处的阶、剩余次数与主除子。

这一层与有限位置一起覆盖 `K` 的全部位置，为乘积公式与除子次数做准备。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 标准坐标 `X` 在 `K` 中的像。 -/
noncomputable def functionFieldX : K :=
  algebraMap F⟮X⟯ K RatFunc.X

/-- `X` 在 `K` 中非零。 -/
theorem functionFieldX_ne_zero : functionFieldX F K ≠ 0 := by
  rw [functionFieldX]
  simpa using (algebraMap F⟮X⟯ K).injective.ne RatFunc.X_ne_zero

/-- 无穷远坐标 `X⁻¹` 在 `K` 中的像。 -/
noncomputable def functionFieldXInv : K :=
  (functionFieldX F K)⁻¹

/-- `X⁻¹` 的像等于 `RatFunc.X⁻¹` 的像。 -/
theorem functionFieldXInv_eq :
    functionFieldXInv F K = algebraMap F⟮X⟯ K (RatFunc.X⁻¹) := by
  simp [functionFieldXInv, functionFieldX, map_inv₀]

/-- `X⁻¹` 在 `F⟮X⟯` 中是超越元。 -/
theorem transcendental_X_inv : Transcendental F (RatFunc.X⁻¹ : F⟮X⟯) := by
  intro h
  exact RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

/-- `X⁻¹` 在 `K` 中仍是超越元。 -/
theorem transcendental_functionFieldXInv :
    Transcendental F (functionFieldXInv F K) := by
  rw [functionFieldXInv_eq]
  rw [transcendental_algebraMap_iff (algebraMap F⟮X⟯ K).injective]
  exact transcendental_X_inv F

/-- 无穷远仿射环 `F[x⁻¹]`。 -/
noncomputable abbrev infinityPolynomials : Subalgebra F K :=
  Algebra.adjoin F {functionFieldXInv F K}

/-- 无穷远坐标生成的中间域 `F(x⁻¹)`。 -/
noncomputable abbrev infinityChartField : IntermediateField F K :=
  IntermediateField.adjoin F {functionFieldXInv F K}

/-- `F[X] ≅ F[x⁻¹]`，把 `X` 送到 `x⁻¹`。 -/
noncomputable def infinityPolynomialsAlgEquiv :
    Polynomial F ≃ₐ[F] ↥(infinityPolynomials F K) :=
  Polynomial.algEquivOfTranscendental (R := F) (s := functionFieldXInv F K)
    (transcendental_functionFieldXInv F K)

/-- 无穷远仿射环是主理想整环。 -/
instance : IsPrincipalIdealRing ↥(infinityPolynomials F K) where
  principal I := by
    let e := infinityPolynomialsAlgEquiv F K
    let φ : Polynomial F →+* ↥(infinityPolynomials F K) := e
    let ψ : ↥(infinityPolynomials F K) →+* Polynomial F := e.symm
    obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal (I.map ψ)
    have hcomp : φ.comp ψ = RingHom.id ↥(infinityPolynomials F K) := by
      ext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    have hI : (I.map ψ).map φ = I := by
      rw [Ideal.map_map, hcomp, Ideal.map_id]
    refine ⟨φ p, ?_⟩
    rw [← hI, hp, Ideal.map_span, Set.image_singleton]

/-- `F[x⁻¹]` 通过子类型包含作用在 `K` 上。 -/
noncomputable instance : Algebra ↥(infinityPolynomials F K) K :=
  ((Subalgebra.val (infinityPolynomials F K)).toRingHom).toAlgebra

/-- `F[x⁻¹] → F(x⁻¹) → K` 是标量塔。 -/
theorem infinityChart_tower :
    IsScalarTower ↥(infinityPolynomials F K) ↥(infinityChartField F K) K where
  smul_assoc x y z := by
    change (algebraMap ↥(infinityChartField F K) K)
          ((algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) x) * y) * z =
      (algebraMap ↥(infinityPolynomials F K) K x) *
        ((algebraMap ↥(infinityChartField F K) K) y * z)
    rw [map_mul, show (algebraMap ↥(infinityPolynomials F K) K x) =
        (algebraMap ↥(infinityChartField F K) K)
          (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) x) from rfl]
    ring

attribute [instance] infinityChart_tower

/-- 无穷远整数环：`F[x⁻¹]` 在 `K` 中的整闭包。 -/
noncomputable abbrev InfinityIntegers : Type _ :=
  integralClosure ↥(infinityPolynomials F K) K

/-- 无穷远中间域在 `K` 上有限维。 -/
instance : FiniteDimensional ↥(infinityChartField F K) K :=
  finiteDimensional_of_adjoin_transcendental (transcendental_functionFieldXInv F K)

/-- 无穷远整数环的分式域是 `K`。 -/
instance : IsFractionRing (InfinityIntegers F K) K :=
  @integralClosure.isFractionRing_of_finite_extension
    ↥(infinityPolynomials F K) ↥(infinityChartField F K) _ K _ _ _ _ _ _ _
    (infinityChart_tower F K) _

/-! ## 标准图 `F(x)` 与可分性

`K` 在 `F⟮X⟯` 上可分。为了把它搬到无穷远中间域 `F(x⁻¹) = F(x)`，
本段临时引入标准图 `F(x)` 及其与 `F⟮X⟯` 的等价。 -/

/-- 标准坐标生成的中间域 `F(x)`。 -/
noncomputable abbrev standardChartField : IntermediateField F K :=
  IntermediateField.adjoin F {functionFieldX F K}

/-- 标准坐标属于 `F(x)`。 -/
theorem mem_standardChartField_X : functionFieldX F K ∈ standardChartField F K := by
  rw [standardChartField]
  exact IntermediateField.subset_adjoin F {functionFieldX F K} (Set.mem_singleton _)

/-- 无穷远坐标也属于 `F(x)`。 -/
theorem mem_standardChartField_XInv : functionFieldXInv F K ∈ standardChartField F K := by
  have hx := mem_standardChartField_X F K
  simpa [functionFieldXInv] using inv_mem hx

/-- `F(x⁻¹) = F(x)`：两个坐标互为逆。 -/
theorem infinityChartField_eq_standard :
    infinityChartField F K = standardChartField F K := by
  apply le_antisymm
  · rw [infinityChartField, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact mem_standardChartField_XInv F K
  · rw [standardChartField, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have hy : functionFieldXInv F K ∈ infinityChartField F K :=
      (IntermediateField.subset_adjoin F {functionFieldXInv F K}) (Set.mem_singleton _)
    change functionFieldX F K ∈ infinityChartField F K
    rw [show functionFieldX F K = (functionFieldXInv F K)⁻¹ by
      simp [functionFieldXInv]]
    exact inv_mem hy

/-- 标准坐标 `x` 是超越元。 -/
theorem transcendental_functionFieldX : Transcendental F (functionFieldX F K) := by
  rw [functionFieldX]
  rw [transcendental_algebraMap_iff (algebraMap F⟮X⟯ K).injective]
  exact RatFunc.transcendental_X

/-- `F⟮X⟯ ≅ F(x)`，把 `X` 送到 `x`。 -/
noncomputable def standardChartAlgEquiv :
    F⟮X⟯ ≃ₐ[F] ↥(standardChartField F K) :=
  RatFunc.algEquivOfTranscendental (functionFieldX F K) (transcendental_functionFieldX F K)

/-- 多项式在 `RatFunc.X` 处的求值就是标准代数映射。 -/
theorem aeval_RatFunc_X (p : Polynomial F) :
    Polynomial.aeval (RatFunc.X : F⟮X⟯) p = algebraMap F[X] F⟮X⟯ p := by
  rw [RatFunc.X,
    Polynomial.aeval_algebraMap_apply (R := F) (A := Polynomial F) (B := F⟮X⟯)
      (x := (Polynomial.X : Polynomial F)) p,
    Polynomial.aeval_X_left_apply]

/-- 标准图的复合映射与标准代数结构一致。 -/
theorem standardChart_algebraMap_comp :
    ((algebraMap ↥(standardChartField F K) K) :
        ↥(standardChartField F K) →+* K).comp
      ((standardChartAlgEquiv F K : F⟮X⟯ ≃ₐ[F] ↥(standardChartField F K)) :
        F⟮X⟯ →+* ↥(standardChartField F K))
      = algebraMap F⟮X⟯ K := by
  apply IsFractionRing.ringHom_ext (A := Polynomial F)
  intro p
  rw [RingHom.comp_apply]
  change algebraMap ↥(standardChartField F K) K
      (RatFunc.algEquivOfTranscendental (functionFieldX F K)
        (transcendental_functionFieldX F K) (algebraMap F[X] F⟮X⟯ p))
      = algebraMap F⟮X⟯ K (algebraMap F[X] F⟮X⟯ p)
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  have hleft : algebraMap ↥(standardChartField F K) K
      (Polynomial.aeval
        (IntermediateField.AdjoinSimple.gen F (functionFieldX F K)) p)
      = Polynomial.aeval (functionFieldX F K) p := by
    change (standardChartField F K).val
        (Polynomial.aeval
          (IntermediateField.AdjoinSimple.gen F (functionFieldX F K)) p)
        = Polynomial.aeval (functionFieldX F K) p
    rw [← Polynomial.aeval_algHom_apply (standardChartField F K).val
      (IntermediateField.AdjoinSimple.gen F (functionFieldX F K)) p]
    rfl
  rw [hleft]
  rw [← aeval_RatFunc_X F p]
  exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F F⟮X⟯ K)
    (RatFunc.X) p

/-- `K` 在无穷远中间域上可分：沿 `F⟮X⟯ ≅ F(x) = F(x⁻¹)` 搬运。 -/
instance : Algebra.IsSeparable ↥(infinityChartField F K) K := by
  let e₁ : F⟮X⟯ ≃+* ↥(infinityChartField F K) :=
    (standardChartAlgEquiv F K).toRingEquiv.trans
      (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm.toRingEquiv
  have he : RingHom.comp (algebraMap ↥(infinityChartField F K) K) ↑e₁ =
      RingHom.comp ↑(RingEquiv.refl K) (algebraMap F⟮X⟯ K) := by
    have hrefl : (↑(RingEquiv.refl K) : K →+* K) = RingHom.id K := rfl
    rw [hrefl, RingHom.id_comp]
    apply IsFractionRing.ringHom_ext (A := Polynomial F)
    intro p
    rw [RingHom.comp_apply]
    have h1 : (↑e₁ : F⟮X⟯ →+* ↥(infinityChartField F K))
        (algebraMap F[X] F⟮X⟯ p)
        = (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm
            ((standardChartAlgEquiv F K) (algebraMap F[X] F⟮X⟯ p)) := rfl
    rw [h1]
    have h2 : algebraMap ↥(infinityChartField F K) K
        ((IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm
          ((standardChartAlgEquiv F K) (algebraMap F[X] F⟮X⟯ p)))
        = algebraMap ↥(standardChartField F K) K
          ((standardChartAlgEquiv F K) (algebraMap F[X] F⟮X⟯ p)) := rfl
    rw [h2]
    exact RingHom.congr_fun (standardChart_algebraMap_comp F K) (algebraMap F[X] F⟮X⟯ p)
  exact Algebra.IsSeparable.of_equiv_equiv e₁ (RingEquiv.refl K) he

/-- 整闭包 `F[x⁻¹] → C → K` 的标量塔。 -/
instance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K := by
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  rfl

/-- 无穷远整数环是 Dedekind 域。 -/
theorem infinityIntegers_isDedekindDomain :
    IsDedekindDomain (InfinityIntegers F K) := by
  haveI tower : IsScalarTower ↥(infinityPolynomials F K) ↥(infinityChartField F K) K :=
    inferInstance
  exact @IsIntegralClosure.isDedekindDomain
    ↥(infinityPolynomials F K) ↥(infinityChartField F K)
    (inferInstance : CommRing ↥(infinityPolynomials F K))
    (inferInstance : Field ↥(infinityChartField F K))
    (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
    (inferInstance : IsFractionRing ↥(infinityPolynomials F K) ↥(infinityChartField F K))
    K (inferInstance : Field K)
    (InfinityIntegers F K)
    (inferInstance : CommRing (InfinityIntegers F K))
    (inferInstance : Algebra ↥(infinityChartField F K) K)
    (inferInstance : Algebra ↥(infinityPolynomials F K) K)
    tower
    (inferInstance : Algebra (InfinityIntegers F K) K)
    (inferInstance : IsIntegralClosure (InfinityIntegers F K) ↥(infinityPolynomials F K) K)
    (inferInstance : Algebra ↥(infinityPolynomials F K) (InfinityIntegers F K))
    (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
    (inferInstance : FiniteDimensional ↥(infinityChartField F K) K)
    (inferInstance : IsDomain ↥(infinityPolynomials F K))
    (inferInstance : Algebra.IsSeparable ↥(infinityChartField F K) K)
    (inferInstance : IsDomain (InfinityIntegers F K))
    (inferInstance : IsDedekindDomain ↥(infinityPolynomials F K))

attribute [instance] infinityIntegers_isDedekindDomain

/-! ## 无穷远位置

与 `FunctionFieldPlace.lean` 的有限位置平行：无穷远位置是
`InfinityIntegers` 的 height-one 素理想，位置处用 adic valuation 定义阶。 -/

/-- 常数域 `F` 通过 `F → F[x⁻¹] → C` 作用在无穷远整数环上。 -/
noncomputable instance infinityIntegersAlgebra :
    Algebra F (InfinityIntegers F K) :=
  ((algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)).comp
    (algebraMap F ↥(infinityPolynomials F K))).toAlgebra

/-- 函数域的无穷远位置。 -/
abbrev InfinityPlace : Type _ :=
  IsDedekindDomain.HeightOneSpectrum (InfinityIntegers F K)

/-- 元素在无穷远位置处的阶。`0` 的阶约定为 `0`。 -/
noncomputable def infinityOrder (P : InfinityPlace F K) (x : K) : ℤ :=
  - WithZero.log (P.valuation K x)

@[simp]
theorem infinityOrder_zero (P : InfinityPlace F K) : infinityOrder F K P 0 = 0 := by
  simp [infinityOrder]

@[simp]
theorem infinityOrder_one (P : InfinityPlace F K) : infinityOrder F K P 1 = 0 := by
  simp [infinityOrder]

/-- 无穷远处阶对乘法可加。 -/
theorem infinityOrder_mul (P : InfinityPlace F K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    infinityOrder F K P (x * y) = infinityOrder F K P x + infinityOrder F K P y := by
  have hvx : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hvy : P.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  simp only [infinityOrder, map_mul, WithZero.log_mul hvx hvy, neg_add]

/-- 无穷远处阶对逆取负。 -/
theorem infinityOrder_inv (P : InfinityPlace F K) (x : K) :
    infinityOrder F K P x⁻¹ = -infinityOrder F K P x := by
  rw [infinityOrder, infinityOrder, map_inv₀, WithZero.log_inv]

/-- 无穷远处阶为零等价于在该位置处可逆。 -/
theorem infinityOrder_eq_zero_iff (P : InfinityPlace F K) {x : K} (hx : x ≠ 0) :
    infinityOrder F K P x = 0 ↔ P.valuation K x = 1 := by
  have hvx : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h
    have hlog : WithZero.log (P.valuation K x) = 0 := by
      simpa [infinityOrder] using neg_eq_zero.mp h
    calc P.valuation K x = WithZero.exp (WithZero.log (P.valuation K x)) :=
          (WithZero.exp_log hvx).symm
      _ = WithZero.exp 0 := by rw [hlog]
      _ = 1 := by simp
  · intro h
    simp [infinityOrder, h]

/-- 无穷远整数环中的单位在所有无穷远位置处的阶为零。 -/
theorem infinityOrder_of_isUnit (P : InfinityPlace F K) {r : InfinityIntegers F K}
    (hr : IsUnit r) :
    infinityOrder F K P (algebraMap (InfinityIntegers F K) K r) = 0 := by
  have hrK : algebraMap (InfinityIntegers F K) K r ≠ 0 :=
    (IsFractionRing.injective (InfinityIntegers F K) K).ne hr.ne_zero
  rw [infinityOrder_eq_zero_iff F K P hrK,
    IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hmem hr)

/-- 无穷远位置的剩余次数：剩余域在常数域上的维数。 -/
noncomputable def infinityDegree (P : InfinityPlace F K) : ℕ :=
  Module.finrank F (InfinityIntegers F K ⧸ P.asIdeal)

/-! ## 无穷远主除子

与有限位置的 `principalDivisor` 平行，用 `InfinityIntegers` 的分式理想分解
定义无穷远除子。 -/

/-- `x` 在无穷远处的主除子。 -/
noncomputable def infinityPrincipalDivisor (x : K) : InfinityPlace F K → ℤ :=
  fun P => FractionalIdeal.count K P
    (FractionalIdeal.spanSingleton (nonZeroDivisors (InfinityIntegers F K)) x)

/-- 无穷远主除子的定义展开。 -/
theorem infinityPrincipalDivisor_apply (x : K) (P : InfinityPlace F K) :
    infinityPrincipalDivisor F K x P = FractionalIdeal.count K P
      (FractionalIdeal.spanSingleton (nonZeroDivisors (InfinityIntegers F K)) x) :=
  rfl

@[simp]
theorem infinityPrincipalDivisor_one :
    infinityPrincipalDivisor F K (1 : K) = 0 := by
  funext P
  simp [infinityPrincipalDivisor, FractionalIdeal.count_one]

/-- 无穷远主除子对乘法可加。 -/
theorem infinityPrincipalDivisor_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    infinityPrincipalDivisor F K (x * y) =
      infinityPrincipalDivisor F K x + infinityPrincipalDivisor F K y := by
  funext P
  have hx' : FractionalIdeal.spanSingleton
      (nonZeroDivisors (InfinityIntegers F K)) x ≠ 0 := by
    rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
  have hy' : FractionalIdeal.spanSingleton
      (nonZeroDivisors (InfinityIntegers F K)) y ≠ 0 := by
    rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
  simp [infinityPrincipalDivisor, map_mul, FractionalIdeal.count_mul K P hx' hy']

/-- 无穷远主除子对逆取负。 -/
theorem infinityPrincipalDivisor_inv (x : K) :
    infinityPrincipalDivisor F K x⁻¹ = -infinityPrincipalDivisor F K x := by
  funext P
  simp [infinityPrincipalDivisor, FractionalIdeal.count_inv]

/-- 无穷远主除子的支撑有限。 -/
theorem infinityPrincipalDivisor_support_finite (x : K) :
    (Function.support (infinityPrincipalDivisor F K x)).Finite := by
  have h := FractionalIdeal.finite_factors (R := InfinityIntegers F K) (K := K)
    (FractionalIdeal.spanSingleton (nonZeroDivisors (InfinityIntegers F K)) x)
  rw [Filter.eventually_cofinite] at h
  simpa [infinityPrincipalDivisor, Function.support] using h

/-- 无穷远主除子作为有限支撑函数。 -/
noncomputable def infinityPrincipalDivisorFinsupp (x : K) : InfinityPlace F K →₀ ℤ :=
  Finsupp.mk (infinityPrincipalDivisor_support_finite F K x).toFinset
    (infinityPrincipalDivisor F K x) (by
      intro P
      rw [Set.Finite.mem_toFinset]
      rfl)

@[simp]
theorem infinityPrincipalDivisorFinsupp_apply (x : K) (P : InfinityPlace F K) :
    infinityPrincipalDivisorFinsupp F K x P = infinityPrincipalDivisor F K x P := by
  simp [infinityPrincipalDivisorFinsupp]

/-- 无穷远除子的次数：系数乘以位置剩余次数后求和。 -/
noncomputable def infinityDivisorDegree (D : InfinityPlace F K →₀ ℤ) : ℤ :=
  D.sum fun P n => n * (infinityDegree F K P : ℤ)

@[simp]
theorem infinityDivisorDegree_zero : infinityDivisorDegree F K 0 = 0 := by
  simp [infinityDivisorDegree]

/-- 无穷远除子次数对加法可加。 -/
theorem infinityDivisorDegree_add (D E : InfinityPlace F K →₀ ℤ) :
    infinityDivisorDegree F K (D + E) =
      infinityDivisorDegree F K D + infinityDivisorDegree F K E := by
  simp only [infinityDivisorDegree]
  rw [Finsupp.sum_add_index']
  · intro P; simp
  · intro P a b; ring

/-- 无穷远除子次数对取负取负。 -/
theorem infinityDivisorDegree_neg (D : InfinityPlace F K →₀ ℤ) :
    infinityDivisorDegree F K (-D) = -infinityDivisorDegree F K D := by
  rw [show -D = 0 - D by abel]
  simp only [infinityDivisorDegree]
  rw [Finsupp.sum_sub_index]
  · simp
  · intro P a b; ring

/-- 主除子在无穷远处的次数。 -/
noncomputable def infinityPrincipalDivisorDegree (x : K) : ℤ :=
  infinityDivisorDegree F K (infinityPrincipalDivisorFinsupp F K x)

/-- 无穷远主除子次数对乘法可加。 -/
theorem infinityPrincipalDivisorDegree_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    infinityPrincipalDivisorDegree F K (x * y) =
      infinityPrincipalDivisorDegree F K x + infinityPrincipalDivisorDegree F K y := by
  have h : infinityPrincipalDivisorFinsupp F K (x * y) =
      infinityPrincipalDivisorFinsupp F K x + infinityPrincipalDivisorFinsupp F K y := by
    apply Finsupp.ext
    intro P
    rw [infinityPrincipalDivisorFinsupp_apply, Finsupp.add_apply,
      infinityPrincipalDivisorFinsupp_apply, infinityPrincipalDivisorFinsupp_apply]
    exact congrFun (infinityPrincipalDivisor_mul F K hx hy) P
  rw [infinityPrincipalDivisorDegree, h, infinityDivisorDegree_add]
  rfl

/-- 无穷远主除子次数对逆取负。 -/
theorem infinityPrincipalDivisorDegree_inv (x : K) :
    infinityPrincipalDivisorDegree F K x⁻¹ = -infinityPrincipalDivisorDegree F K x := by
  have h : infinityPrincipalDivisorFinsupp F K x⁻¹ =
      -infinityPrincipalDivisorFinsupp F K x := by
    apply Finsupp.ext
    intro P
    rw [infinityPrincipalDivisorFinsupp_apply, Finsupp.neg_apply,
      infinityPrincipalDivisorFinsupp_apply]
    exact congrFun (infinityPrincipalDivisor_inv F K x) P
  rw [infinityPrincipalDivisorDegree, h, infinityDivisorDegree_neg]
  rfl

end FormalDerivative
