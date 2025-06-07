import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# 函数域的有限位置与阶

设 `K` 是 `F` 上的函数域（`K / F(X)` 有限可分）。本文件把
`FunctionField.ringOfIntegers F K` 的 height-one 素理想当作有限位置，
并用 Mathlib 的 adic valuation 定义元素在位置处的阶。

这一层是函数域 abc 的一般亏格证明所需的几何入口：后续文件在此基础上
定义除子、次数、根基与典范除子，而不再依赖 `k(t)` 的特殊坐标。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]

/-- 函数域 `K/F` 的整数环，即 `F[X]` 在 `K` 中的整闭包。 -/
abbrev FunctionFieldIntegers : Type _ :=
  ringOfIntegers F K

/-- 常数域 `F` 通过 `F → F[X] → O_K` 作用在整数环上。 -/
noncomputable instance functionFieldIntegersAlgebra :
    Algebra F (ringOfIntegers F K) :=
  ((algebraMap F[X] (ringOfIntegers F K)).comp (algebraMap F F[X])).toAlgebra

/-- 函数域的有限位置：整数环的 height-one 素理想。 -/
abbrev FinitePlace : Type _ :=
  IsDedekindDomain.HeightOneSpectrum (ringOfIntegers F K)

/-- 元素在有限位置处的阶。`0` 的阶约定为 `0`。 -/
noncomputable def placeOrder (P : FinitePlace F K) (x : K) : ℤ :=
  - WithZero.log (P.valuation K x)

/-- 位置的剩余次数：剩余域在常数域上的维数。 -/
noncomputable def placeDegree (P : FinitePlace F K) : ℕ :=
  Module.finrank F (ringOfIntegers F K ⧸ P.asIdeal)

@[simp]
theorem placeOrder_zero (P : FinitePlace F K) : placeOrder F K P 0 = 0 := by
  simp [placeOrder]

@[simp]
theorem placeOrder_one (P : FinitePlace F K) : placeOrder F K P 1 = 0 := by
  simp [placeOrder]

/-- 阶对乘法可加。 -/
theorem placeOrder_mul (P : FinitePlace F K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrder F K P (x * y) = placeOrder F K P x + placeOrder F K P y := by
  have hvx : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hvy : P.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  simp only [placeOrder, map_mul, WithZero.log_mul hvx hvy, neg_add]

/-- 阶对逆取负。 -/
theorem placeOrder_inv (P : FinitePlace F K) (x : K) :
    placeOrder F K P x⁻¹ = -placeOrder F K P x := by
  rw [placeOrder, placeOrder, map_inv₀, WithZero.log_inv]

/-- 阶为零等价于在该位置处可逆。 -/
theorem placeOrder_eq_zero_iff (P : FinitePlace F K) {x : K} (hx : x ≠ 0) :
    placeOrder F K P x = 0 ↔ P.valuation K x = 1 := by
  have hvx : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h
    have hlog : WithZero.log (P.valuation K x) = 0 := by
      simpa [placeOrder] using neg_eq_zero.mp h
    calc P.valuation K x = WithZero.exp (WithZero.log (P.valuation K x)) :=
          (WithZero.exp_log hvx).symm
      _ = WithZero.exp 0 := by rw [hlog]
      _ = 1 := by simp
  · intro h
    simp [placeOrder, h]

/-- 整数环中的单位在所有有限位置处的阶为零。 -/
theorem placeOrder_of_isUnit (P : FinitePlace F K) {r : ringOfIntegers F K}
    (hr : IsUnit r) :
    placeOrder F K P (algebraMap (ringOfIntegers F K) K r) = 0 := by
  have hrK : algebraMap (ringOfIntegers F K) K r ≠ 0 :=
    (IsFractionRing.injective (ringOfIntegers F K) K).ne hr.ne_zero
  rw [placeOrder_eq_zero_iff F K P hrK,
    IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hmem hr)

/-- 整数环元素在位置处的阶等于该位置在主理想中的重数。

这是把位置阶与 Dedekind 域的理想分解连接起来的关键接口。 -/
theorem placeOrder_algebraMap_eq_multiplicity (P : FinitePlace F K)
    {r : ringOfIntegers F K} (hr : r ≠ 0) :
    placeOrder F K P (algebraMap (ringOfIntegers F K) K r) =
      (multiplicity P.asIdeal (Ideal.span {r}) : ℤ) := by
  rw [placeOrder, P.valuation_of_algebraMap r,
    P.intValuation_eq_exp_neg_multiplicity hr]
  simp

/-! ## 主除子

用 Dedekind 域的分式理想分解 `FractionalIdeal.count` 定义主除子。这样
“除子只在前述有限个位置处非零”直接来自 `FractionalIdeal.finite_factors`，
不依赖额外的紧性论证。 -/

/-- `x` 的主除子：在每个有限位置处的分式理想重数。 -/
noncomputable def principalDivisor (x : K) : FinitePlace F K → ℤ :=
  fun P => FractionalIdeal.count K P
    (FractionalIdeal.spanSingleton (nonZeroDivisors (ringOfIntegers F K)) x)

/-- 主除子的定义展开。 -/
theorem principalDivisor_apply (x : K) (P : FinitePlace F K) :
    principalDivisor F K x P = FractionalIdeal.count K P
      (FractionalIdeal.spanSingleton (nonZeroDivisors (ringOfIntegers F K)) x) :=
  rfl

@[simp]
theorem principalDivisor_one : principalDivisor F K (1 : K) = 0 := by
  funext P
  simp [principalDivisor, FractionalIdeal.count_one]

/-- 主除子对乘法可加。 -/
theorem principalDivisor_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    principalDivisor F K (x * y) = principalDivisor F K x + principalDivisor F K y := by
  funext P
  have hx' : FractionalIdeal.spanSingleton (nonZeroDivisors (ringOfIntegers F K)) x ≠ 0 := by
    rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
  have hy' : FractionalIdeal.spanSingleton (nonZeroDivisors (ringOfIntegers F K)) y ≠ 0 := by
    rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
  simp [principalDivisor, map_mul, FractionalIdeal.count_mul K P hx' hy']

/-- 主除子对逆取负。 -/
theorem principalDivisor_inv (x : K) :
    principalDivisor F K x⁻¹ = -principalDivisor F K x := by
  funext P
  simp [principalDivisor, FractionalIdeal.count_inv]

/-- 有限除子的次数：系数乘以位置剩余次数后求和。 -/
noncomputable def divisorDegree (D : FinitePlace F K →₀ ℤ) : ℤ :=
  D.sum fun P n => n * (placeDegree F K P : ℤ)

@[simp]
theorem divisorDegree_zero : divisorDegree F K 0 = 0 := by
  simp [divisorDegree]

/-- 除子次数对加法可加。 -/
theorem divisorDegree_add (D E : FinitePlace F K →₀ ℤ) :
    divisorDegree F K (D + E) = divisorDegree F K D + divisorDegree F K E := by
  simp only [divisorDegree]
  rw [Finsupp.sum_add_index']
  · intro P; simp
  · intro P a b; ring

/-- 除子次数对减法可减。 -/
theorem divisorDegree_sub (D E : FinitePlace F K →₀ ℤ) :
    divisorDegree F K (D - E) = divisorDegree F K D - divisorDegree F K E := by
  simp only [divisorDegree]
  rw [Finsupp.sum_sub_index]
  intro P a b; ring

/-- 除子次数对取负取负。 -/
theorem divisorDegree_neg (D : FinitePlace F K →₀ ℤ) :
    divisorDegree F K (-D) = -divisorDegree F K D := by
  rw [show -D = 0 - D by abel, divisorDegree_sub, divisorDegree_zero, zero_sub]

/-- 主除子的支撑有限。 -/
theorem principalDivisor_support_finite (x : K) :
    (Function.support (principalDivisor F K x)).Finite := by
  have h := FractionalIdeal.finite_factors (R := ringOfIntegers F K) (K := K)
    (FractionalIdeal.spanSingleton (nonZeroDivisors (ringOfIntegers F K)) x)
  rw [Filter.eventually_cofinite] at h
  simpa [principalDivisor, Function.support] using h

/-- 主除子作为有限支撑函数。 -/
noncomputable def principalDivisorFinsupp (x : K) : FinitePlace F K →₀ ℤ :=
  Finsupp.mk (principalDivisor_support_finite F K x).toFinset
    (principalDivisor F K x) (by
      intro P
      rw [Set.Finite.mem_toFinset]
      rfl)

@[simp]
theorem principalDivisorFinsupp_apply (x : K) (P : FinitePlace F K) :
    principalDivisorFinsupp F K x P = principalDivisor F K x P := by
  simp [principalDivisorFinsupp]

/-- 主除子的次数。 -/
noncomputable def principalDivisorDegree (x : K) : ℤ :=
  divisorDegree F K (principalDivisorFinsupp F K x)

/-- 主除子次数对乘法可加。 -/
theorem principalDivisorDegree_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    principalDivisorDegree F K (x * y) =
      principalDivisorDegree F K x + principalDivisorDegree F K y := by
  have h : principalDivisorFinsupp F K (x * y) =
      principalDivisorFinsupp F K x + principalDivisorFinsupp F K y := by
    apply Finsupp.ext
    intro P
    rw [principalDivisorFinsupp_apply, Finsupp.add_apply,
      principalDivisorFinsupp_apply, principalDivisorFinsupp_apply]
    exact congrFun (principalDivisor_mul F K hx hy) P
  rw [principalDivisorDegree, h, divisorDegree_add]
  rfl

/-- 主除子次数对逆取负。 -/
theorem principalDivisorDegree_inv (x : K) :
    principalDivisorDegree F K x⁻¹ = -principalDivisorDegree F K x := by
  have h : principalDivisorFinsupp F K x⁻¹ = -principalDivisorFinsupp F K x := by
    apply Finsupp.ext
    intro P
    rw [principalDivisorFinsupp_apply, Finsupp.neg_apply,
      principalDivisorFinsupp_apply]
    exact congrFun (principalDivisor_inv F K x) P
  rw [principalDivisorDegree, h, divisorDegree_neg]
  rfl

/-- 除子的正部次数：只对正系数求和。 -/
noncomputable def divisorPositivePartDegree (D : FinitePlace F K →₀ ℤ) : ℤ :=
  D.sum fun P n => max 0 n * (placeDegree F K P : ℤ)

/-- 正部次数非负。 -/
theorem divisorPositivePartDegree_nonneg (D : FinitePlace F K →₀ ℤ) :
    0 ≤ divisorPositivePartDegree F K D := by
  rw [divisorPositivePartDegree]
  refine Finsupp.sum_nonneg ?_
  intro P n
  exact mul_nonneg (by positivity) (by positivity)

/-- 主除子的有限零点次数。 -/
noncomputable def finiteZeroDegree (x : K) : ℤ :=
  divisorPositivePartDegree F K (principalDivisorFinsupp F K x)

/-- 主除子的有限极点次数。 -/
noncomputable def finitePoleDegree (x : K) : ℤ :=
  divisorPositivePartDegree F K (-principalDivisorFinsupp F K x)

@[simp]
theorem finiteZeroDegree_nonneg (x : K) : 0 ≤ finiteZeroDegree F K x :=
  divisorPositivePartDegree_nonneg F K _

@[simp]
theorem finitePoleDegree_nonneg (x : K) : 0 ≤ finitePoleDegree F K x :=
  divisorPositivePartDegree_nonneg F K _

end FormalDerivative
