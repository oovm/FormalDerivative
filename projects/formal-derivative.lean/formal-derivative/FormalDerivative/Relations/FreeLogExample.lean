import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

import FormalDerivative.Algebra.HasseSchmidt
import FormalDerivative.Algebra.MonoidAlgebra
import FormalDerivative.Foundation.F1
import FormalDerivative.Relations.QuotientDerivation

/-!
# 自由的乘法对象、广义对数与按问题附加关系

本文件给出 B1 的一个完整实例：

* 乘法对象取二元自由交换幺半群（生成元 `x, y`）；
* 广义对数形式映射取 `ℓ x = 1`、`ℓ y = -1`，并加法延拓；
* 在自由幺半群代数上加入关系 `x * y = 1`；
* 关系理想在权导子 `∂_ℓ` 下稳定，因而导子下降到商代数；
* 结论：在商中 `x` 与 `y` 互为逆元，且 `∂_ℓ` 仍然合法。

这里没有要求源乘法对象具有全局普通加法；附加关系只加在自由线性化后的代数上。
-/

namespace FormalDerivative
namespace FreeLogExample

/-- 二元自由交换幺半群：`(m, n)` 对应 `x ^ m * y ^ n`。 -/
abbrev FreeMonoid2 : Type := Multiplicative (ℕ × ℕ)

/-- 生成元 `x`。 -/
def genX : FreeMonoid2 :=
  Multiplicative.ofAdd (1, 0)

/-- 生成元 `y`。 -/
def genY : FreeMonoid2 :=
  Multiplicative.ofAdd (0, 1)

/-- B1 的乘法对象：二元自由交换幺半群作为一元域对象。 -/
def freeF1Object : F1.F1Object :=
  F1.F1Object.of FreeMonoid2

/-- 自由线性化：一元域对象的幺半群代数。 -/
abbrev FreeAlgebra : Type :=
  F1.linearize freeF1Object ℚ

/-- 原乘法对象进入自由线性化的典范比较映射。 -/
noncomputable def freeLinearizeOf : FreeMonoid2 →* FreeAlgebra :=
  F1.linearizeOf freeF1Object ℚ

/-- 自由权重对数：`ℓ (x ^ m * y ^ n) = m - n`。 -/
noncomputable def freeLog : LogMap FreeMonoid2 ℚ where
  toFun g :=
    Multiplicative.ofAdd
      (((Multiplicative.toAdd g).1 : ℚ) - ((Multiplicative.toAdd g).2 : ℚ))
  map_one' := by
    change Multiplicative.ofAdd ((0 : ℚ) - 0) = Multiplicative.ofAdd 0
    norm_num
  map_mul' g h := by
    change Multiplicative.ofAdd
        (((Multiplicative.toAdd (g * h)).1 : ℚ) -
          ((Multiplicative.toAdd (g * h)).2 : ℚ)) =
      Multiplicative.ofAdd
          (((Multiplicative.toAdd g).1 : ℚ) - ((Multiplicative.toAdd g).2 : ℚ)) *
        Multiplicative.ofAdd
          (((Multiplicative.toAdd h).1 : ℚ) - ((Multiplicative.toAdd h).2 : ℚ))
    rw [show
      Multiplicative.ofAdd
          (((Multiplicative.toAdd g).1 : ℚ) - ((Multiplicative.toAdd g).2 : ℚ)) *
        Multiplicative.ofAdd
          (((Multiplicative.toAdd h).1 : ℚ) - ((Multiplicative.toAdd h).2 : ℚ)) =
      Multiplicative.ofAdd
          ((((Multiplicative.toAdd g).1 : ℚ) - ((Multiplicative.toAdd g).2 : ℚ)) +
            (((Multiplicative.toAdd h).1 : ℚ) - ((Multiplicative.toAdd h).2 : ℚ)))
      from rfl]
    congr 1
    change (((Multiplicative.toAdd g + Multiplicative.toAdd h).1 : ℚ) -
        ((Multiplicative.toAdd g + Multiplicative.toAdd h).2 : ℚ)) =
      (((Multiplicative.toAdd g).1 : ℚ) - ((Multiplicative.toAdd g).2 : ℚ)) +
        (((Multiplicative.toAdd h).1 : ℚ) - ((Multiplicative.toAdd h).2 : ℚ))
    simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
    ring

/-- 权函数：把 `freeLog` 的加法值作为系数。 -/
noncomputable def freeWeight (g : FreeMonoid2) : ℚ :=
  Multiplicative.toAdd (freeLog g)

/-- 权函数在乘法上加性。 -/
theorem freeWeight_mul (a b : FreeMonoid2) :
    freeWeight (a * b) = freeWeight a + freeWeight b :=
  LogMap.map_mul_add freeLog a b

@[simp]
theorem freeWeight_one : freeWeight 1 = 0 :=
  LogMap.map_one' freeLog

@[simp]
theorem freeWeight_genX : freeWeight genX = 1 := by
  unfold freeWeight genX freeLog
  norm_num

@[simp]
theorem freeWeight_genY : freeWeight genY = -1 := by
  unfold freeWeight genY freeLog
  norm_num

/-- `x * y` 的权重为零，这正是关系 `x * y = 1` 与微分的相容点。 -/
@[simp]
theorem freeWeight_genX_mul_genY : freeWeight (genX * genY) = 0 := by
  rw [freeWeight_mul, freeWeight_genX, freeWeight_genY]
  norm_num

/-- 自由幺半群代数上的权导子 `∂_ℓ`。 -/
noncomputable def derivation : WeightedEnd ℚ FreeMonoid2 :=
  weightedDerivation freeWeight

/-- 权导子接入项目统一的 `IsDerivation` 接口。 -/
theorem isDerivation : IsDerivation derivation where
  map_add a b := derivation.map_add a b
  map_mul a b := weightedDerivation_leibniz freeWeight freeWeight_mul a b

/-- 按问题附加的关系：`x * y = 1`，即 `[x * y] - [1]`。 -/
noncomputable def relation : MonoidAlgebra ℚ FreeMonoid2 :=
  MonoidAlgebra.single (genX * genY) (1 : ℚ) - MonoidAlgebra.single 1 (1 : ℚ)

/-- 关系理想。 -/
noncomputable def relationIdeal : Ideal (MonoidAlgebra ℚ FreeMonoid2) :=
  Ideal.span ({relation} : Set (MonoidAlgebra ℚ FreeMonoid2))

/-- 关系在权导子下取零。 -/
theorem derivation_relation : derivation relation = 0 := by
  simp [derivation, relation, weightedDerivation_single]

/-- 关系理想在权导子下稳定：这就是“按问题补充关系”与“广义微分”的相容条件。 -/
theorem relationIdeal_stable : IdealStable derivation relationIdeal := by
  change IdealStable derivation (Ideal.span ({relation} : Set (MonoidAlgebra ℚ FreeMonoid2)))
  rw [idealStable_span_singleton_iff isDerivation relation]
  rw [derivation_relation]
  exact Ideal.zero_mem _

/-- 比较映射：自由幺半群代数进入关系商。 -/
noncomputable def comparisonMap :
    MonoidAlgebra ℚ FreeMonoid2 →+* MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal :=
  Ideal.Quotient.mk relationIdeal

/-- 稳定关系上的商导子。 -/
noncomputable def quotientDeriv :
    MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal →
      MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal :=
  quotientDerivation derivation relationIdeal isDerivation relationIdeal_stable

/-- B1 的结论：在加入关系 `x * y = 1` 后，`x` 与 `y` 在商中互为逆元。 -/
theorem genX_mul_genY_eq_one_in_quotient :
    Ideal.Quotient.mk relationIdeal (MonoidAlgebra.single genX (1 : ℚ)) *
      Ideal.Quotient.mk relationIdeal (MonoidAlgebra.single genY (1 : ℚ)) = 1 := by
  have hmem : MonoidAlgebra.single (genX * genY) (1 : ℚ) -
      MonoidAlgebra.single 1 (1 : ℚ) ∈ relationIdeal :=
    Ideal.subset_span (Set.mem_singleton relation)
  have heq : Ideal.Quotient.mk relationIdeal
        (MonoidAlgebra.single (genX * genY) (1 : ℚ)) =
      Ideal.Quotient.mk relationIdeal (MonoidAlgebra.single 1 (1 : ℚ)) := by
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact hmem
  calc
    Ideal.Quotient.mk relationIdeal (MonoidAlgebra.single genX (1 : ℚ)) *
        Ideal.Quotient.mk relationIdeal (MonoidAlgebra.single genY (1 : ℚ)) =
      Ideal.Quotient.mk relationIdeal
        (MonoidAlgebra.single genX (1 : ℚ) * MonoidAlgebra.single genY (1 : ℚ)) := by
      rw [← map_mul]
    _ = Ideal.Quotient.mk relationIdeal
        (MonoidAlgebra.single (genX * genY) (1 : ℚ)) := by
      rw [MonoidAlgebra.single_mul_single]
      simp
    _ = Ideal.Quotient.mk relationIdeal (MonoidAlgebra.single 1 (1 : ℚ)) := heq
    _ = 1 := by
      have h : MonoidAlgebra.single (1 : FreeMonoid2) (1 : ℚ) = 1 :=
        MonoidAlgebra.one_def.symm
      rw [h, map_one]

/-! ## 显式比较实现与非退化性

把商实现到 Laurent 多项式环 `ℚ[t,t⁻¹]`：`x ↦ t`、`y ↦ t⁻¹`。由此证明

* 商不是零环；
* 商导子在 `x` 上非零；
* 商导子与 `t · d/dt` 对应。

同时记录信息损失：`x * y` 与 `1` 在商中被识别，但它们在自由代数中不相等，
因此原对象到商的映射不是单射。
-/

/-- 到 Laurent 多项式环的乘法映射：`x ↦ t`、`y ↦ t⁻¹`。 -/
noncomputable def laurentPoint : FreeMonoid2 →* LaurentPolynomial ℚ where
  toFun g :=
    LaurentPolynomial.T (((Multiplicative.toAdd g).1 : ℤ) - ((Multiplicative.toAdd g).2 : ℤ))
  map_one' := by
    change LaurentPolynomial.T ((0 : ℤ) - 0) = 1
    simp [LaurentPolynomial.T_zero]
  map_mul' g h := by
    change LaurentPolynomial.T
        (((Multiplicative.toAdd g + Multiplicative.toAdd h).1 : ℤ) -
          ((Multiplicative.toAdd g + Multiplicative.toAdd h).2 : ℤ)) =
      LaurentPolynomial.T
          (((Multiplicative.toAdd g).1 : ℤ) - ((Multiplicative.toAdd g).2 : ℤ)) *
        LaurentPolynomial.T
          (((Multiplicative.toAdd h).1 : ℤ) - ((Multiplicative.toAdd h).2 : ℤ))
    rw [← LaurentPolynomial.T_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
    ring

/-- `laurentPoint` 在单个元素上的取值。 -/
@[simp]
theorem laurentPoint_apply (g : FreeMonoid2) :
    laurentPoint g =
      LaurentPolynomial.T (((Multiplicative.toAdd g).1 : ℤ) - ((Multiplicative.toAdd g).2 : ℤ)) :=
  rfl

/-- 自由线性化到 Laurent 多项式的比较代数同态。 -/
noncomputable def freeToLaurent :
    MonoidAlgebra ℚ FreeMonoid2 →ₐ[ℚ] LaurentPolynomial ℚ :=
  (MonoidAlgebra.lift ℚ (LaurentPolynomial ℚ) FreeMonoid2) laurentPoint

@[simp]
theorem freeToLaurent_of (m : FreeMonoid2) :
    freeToLaurent (MonoidAlgebra.of ℚ FreeMonoid2 m) = laurentPoint m := by
  simp [freeToLaurent]

@[simp]
theorem freeToLaurent_single (m : FreeMonoid2) (r : ℚ) :
    freeToLaurent (MonoidAlgebra.single m r) = r • laurentPoint m := by
  simp [freeToLaurent]

@[simp]
theorem laurentPoint_genX : laurentPoint genX = LaurentPolynomial.T (1 : ℤ) := by
  simp [laurentPoint, genX]

@[simp]
theorem laurentPoint_genY : laurentPoint genY = LaurentPolynomial.T (-1 : ℤ) := by
  simp [laurentPoint, genY]

theorem laurentPoint_genX_mul_genY : laurentPoint (genX * genY) = 1 := by
  rw [map_mul, laurentPoint_genX, laurentPoint_genY, ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

/-- 关系在比较映射下取零。 -/
theorem freeToLaurent_relation : freeToLaurent relation = 0 := by
  rw [relation, map_sub, freeToLaurent_single, freeToLaurent_single,
    laurentPoint_genX_mul_genY, map_one]
  simp

/-- 关系商到 Laurent 多项式的比较同态。 -/
noncomputable def quotientToLaurent :
    (MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) →+* LaurentPolynomial ℚ :=
  Ideal.Quotient.lift relationIdeal freeToLaurent.toRingHom (by
    intro a ha
    have hle : relationIdeal ≤ RingHom.ker freeToLaurent.toRingHom := by
      rw [relationIdeal, Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simpa [RingHom.mem_ker] using freeToLaurent_relation
    exact hle ha)

@[simp]
theorem quotientToLaurent_mk (a : MonoidAlgebra ℚ FreeMonoid2) :
    quotientToLaurent (Ideal.Quotient.mk relationIdeal a) = freeToLaurent a :=
  rfl

/-- 比较映射把商中的 `x` 送到 `t`。 -/
@[simp]
theorem quotientToLaurent_genX :
    quotientToLaurent (Ideal.Quotient.mk relationIdeal
      (MonoidAlgebra.of ℚ FreeMonoid2 genX)) = LaurentPolynomial.T (1 : ℤ) := by
  rw [quotientToLaurent_mk, freeToLaurent_of, laurentPoint_genX]

/-- 比较映射把商中的 `y` 送到 `t⁻¹`。 -/
@[simp]
theorem quotientToLaurent_genY :
    quotientToLaurent (Ideal.Quotient.mk relationIdeal
      (MonoidAlgebra.of ℚ FreeMonoid2 genY)) = LaurentPolynomial.T (-1 : ℤ) := by
  rw [quotientToLaurent_mk, freeToLaurent_of, laurentPoint_genY]

/-- 商环非平凡：比较映射把 `1` 送到 Laurent 多项式中的 `1`。 -/
theorem quotient_one_ne_zero : (1 : MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) ≠ 0 := by
  intro h
  have h' := congrArg quotientToLaurent h
  rw [map_one, map_zero] at h'
  exact one_ne_zero h'

instance : Nontrivial (MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) :=
  ⟨0, 1, fun h => quotient_one_ne_zero h.symm⟩

/-- `T 1` 在 Laurent 多项式环中非零。 -/
theorem laurent_T_one_ne_zero : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℚ) ≠ 0 := by
  intro h
  have h1 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℚ) *
      LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]
    norm_num [LaurentPolynomial.T_zero]
  rw [h] at h1
  simpa using h1.symm

/-- Laurent 多项式上的 `t · d/dt`：在 `T k` 上取 `k • T k`。 -/
noncomputable def laurentDerivation : LaurentPolynomial ℚ →ₗ[ℚ] LaurentPolynomial ℚ :=
  (Finsupp.linearCombination ℚ (fun k : ℤ => (k : ℚ) • LaurentPolynomial.T k)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℚ (S := ℚ) (M := ℤ)).toLinearMap

/-- `laurentDerivation` 在单项式上的取值。 -/
theorem laurentDerivation_T (k : ℤ) :
    laurentDerivation (LaurentPolynomial.T k) = (k : ℚ) • LaurentPolynomial.T k := by
  have hcoeff : (AddMonoidAlgebra.coeffLinearEquiv ℚ (S := ℚ) (M := ℤ))
      (LaurentPolynomial.T k) = Finsupp.single k (1 : ℚ) := by
    change (LaurentPolynomial.T k).coeff = Finsupp.single k (1 : ℚ)
    rw [show LaurentPolynomial.T k = AddMonoidAlgebra.single k (1 : ℚ) from rfl]
    exact AddMonoidAlgebra.coeff_single k 1
  rw [laurentDerivation, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcoeff,
    Finsupp.linearCombination_single]
  simp

/-- 自由代数上的比较：权导子对应 `t · d/dt`。 -/
theorem freeToLaurent_derivation (a : MonoidAlgebra ℚ FreeMonoid2) :
    freeToLaurent (derivation a) = laurentDerivation (freeToLaurent a) := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
      simp only [derivation, MonoidAlgebra.of_apply, weightedDerivation_single, one_mul]
      rw [freeToLaurent_single, freeToLaurent_single]
      have hw : freeWeight m =
          (((Multiplicative.toAdd m).1 : ℤ) - ((Multiplicative.toAdd m).2 : ℤ) : ℚ) := by
        simp [freeWeight, freeLog]
      simp only [one_smul, laurentPoint_apply]
      rw [laurentDerivation_T, hw]
      push_cast
      ring
  | add a b ih1 ih2 =>
      rw [show derivation (a + b) = derivation a + derivation b from map_add derivation a b,
        map_add, ih1, ih2, map_add]
      exact (map_add laurentDerivation (freeToLaurent a) (freeToLaurent b)).symm
  | smul r a ih =>
      rw [show derivation (r • a) = r • derivation a from map_smul derivation r a,
        map_smul, ih, map_smul]
      exact (map_smul laurentDerivation r (freeToLaurent a)).symm

/-- 商导子在代表元上的取值。 -/
@[simp]
theorem quotientDeriv_mk (a : MonoidAlgebra ℚ FreeMonoid2) :
    quotientDeriv (Ideal.Quotient.mk relationIdeal a) =
      Ideal.Quotient.mk relationIdeal (derivation a) := by
  have h := quotientDerivation_mk derivation relationIdeal isDerivation relationIdeal_stable
    (a := a)
  simpa [quotientDeriv] using h

/-- 商导子在比较映射下对应 `t · d/dt`。 -/
theorem quotientToLaurent_quotientDeriv (a : MonoidAlgebra ℚ FreeMonoid2) :
    quotientToLaurent (quotientDeriv (Ideal.Quotient.mk relationIdeal a)) =
      laurentDerivation (quotientToLaurent (Ideal.Quotient.mk relationIdeal a)) := by
  rw [quotientDeriv_mk, quotientToLaurent_mk, quotientToLaurent_mk, freeToLaurent_derivation]

/-- 商导子在 `x` 上的像就是 `t`。 -/
theorem quotientToLaurent_quotientDeriv_genX :
    quotientToLaurent (quotientDeriv (Ideal.Quotient.mk relationIdeal
      (MonoidAlgebra.of ℚ FreeMonoid2 genX))) = LaurentPolynomial.T (1 : ℤ) := by
  rw [quotientToLaurent_quotientDeriv, quotientToLaurent_genX, laurentDerivation_T]
  norm_num

/-- 商导子在 `x` 上非零。 -/
theorem quotientDeriv_genX_ne_zero :
    quotientDeriv (Ideal.Quotient.mk relationIdeal
      (MonoidAlgebra.of ℚ FreeMonoid2 genX)) ≠ 0 := by
  intro h
  have h0 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℚ) = 0 := by
    have := congrArg quotientToLaurent h
    rwa [quotientToLaurent_quotientDeriv_genX, map_zero] at this
  exact laurent_T_one_ne_zero h0

/-- 信息损失：`x * y` 与 `1` 在商中被识别，但在自由代数中并不相等。 -/
theorem relation_identifies_distinct :
    Ideal.Quotient.mk relationIdeal (MonoidAlgebra.of ℚ FreeMonoid2 (genX * genY)) =
      Ideal.Quotient.mk relationIdeal (1 : MonoidAlgebra ℚ FreeMonoid2) ∧
    MonoidAlgebra.of ℚ FreeMonoid2 (genX * genY) ≠ 1 := by
  constructor
  · have hmem : MonoidAlgebra.of ℚ FreeMonoid2 (genX * genY) - 1 ∈ relationIdeal := by
      have h' : MonoidAlgebra.of ℚ FreeMonoid2 (genX * genY) - 1 = relation := by
        simp [relation, MonoidAlgebra.of_apply, MonoidAlgebra.one_def]
      rw [h']
      exact Ideal.subset_span (Set.mem_singleton relation)
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hmem
  · intro h
    have h' : MonoidAlgebra.of ℚ FreeMonoid2 (genX * genY) =
        MonoidAlgebra.of ℚ FreeMonoid2 (1 : FreeMonoid2) := by
      simpa [MonoidAlgebra.of_apply, MonoidAlgebra.one_def] using h
    have hxy : genX * genY ≠ (1 : FreeMonoid2) := by decide
    exact hxy (MonoidAlgebra.of_injective h')

/-- 原乘法对象到关系商的映射不是单射。 -/
theorem comparisonMap_not_injective : ¬ Function.Injective comparisonMap :=
  fun hinj => relation_identifies_distinct.2 (hinj relation_identifies_distinct.1)

/-! ## 高阶结构在关系商上的下降

关系理想对权导子的所有迭代稳定，因此除以阶乘的高阶算子 `(1/n!) ∂^n` 也下降到商，
并在商上满足乘积公式。商结构的一阶部分就是已有的商导子；在 `x` 上的取值
`(1/n!) [x]` 非零，说明高阶层保留了非平凡的微分信息。
-/

/-- 关系理想对权导子的任意迭代稳定。 -/
theorem relationIdeal_stable_iterate (n : ℕ) :
    IdealStable (weightedDerivationIter freeWeight n) relationIdeal := by
  intro x hx
  rw [weightedDerivationIter_apply_eq_iterate]
  exact relationIdeal_stable.iterate n x hx

/-- 除以阶乘的高阶算子在关系商上的下降（函数层面）。 -/
noncomputable def quotientDividedDeriv (n : ℕ) :
    (MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) →
      (MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) :=
  Quotient.lift
    (fun a => Ideal.Quotient.mk relationIdeal (dividedWeightedDerivation freeWeight n a))
    (by
      intro a b hab
      have hmem : a - b ∈ relationIdeal := by
        simpa [Submodule.quotientRel_def] using hab
      have hstable : dividedWeightedDerivation freeWeight n (a - b) ∈ relationIdeal := by
        show ((n.factorial : ℚ)⁻¹) • weightedDerivationIter freeWeight n (a - b) ∈ relationIdeal
        rw [Algebra.smul_def]
        exact Submodule.smul_mem relationIdeal
          (algebraMap ℚ (MonoidAlgebra ℚ FreeMonoid2) ((n.factorial : ℚ)⁻¹))
          (relationIdeal_stable_iterate n (a - b) hmem)
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      rwa [← (dividedWeightedDerivation freeWeight n).map_sub])

@[simp]
theorem quotientDividedDeriv_mk (n : ℕ) (a : MonoidAlgebra ℚ FreeMonoid2) :
    quotientDividedDeriv n (Ideal.Quotient.mk relationIdeal a) =
      Ideal.Quotient.mk relationIdeal (dividedWeightedDerivation freeWeight n a) :=
  rfl

@[simp]
theorem quotientDividedDeriv_mk' (n : ℕ) (a : MonoidAlgebra ℚ FreeMonoid2) :
    quotientDividedDeriv n (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (p := relationIdeal) (dividedWeightedDerivation freeWeight n a) :=
  rfl

/-- 下降后的算子在商上可加。 -/
theorem quotientDividedDeriv_add (n : ℕ)
    (x y : MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) :
    quotientDividedDeriv n (x + y) =
      quotientDividedDeriv n x + quotientDividedDeriv n y := by
  induction x using Submodule.Quotient.induction_on with
  | _ a =>
    induction y using Submodule.Quotient.induction_on with
    | _ b =>
      rw [← Submodule.Quotient.mk_add, quotientDividedDeriv_mk', quotientDividedDeriv_mk',
        quotientDividedDeriv_mk']
      rw [map_add, ← Submodule.Quotient.mk_add]

/-- 下降后的算子对有理数系数线性。 -/
theorem quotientDividedDeriv_smul (n : ℕ) (c : ℚ)
    (x : MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) :
    quotientDividedDeriv n (c • x) = c • quotientDividedDeriv n x := by
  induction x using Submodule.Quotient.induction_on with
  | _ a =>
    rw [← Submodule.Quotient.mk_smul, quotientDividedDeriv_mk', quotientDividedDeriv_mk']
    rw [map_smul, Submodule.Quotient.mk_smul]

/-- 下降后的高阶算子作为线性映射。 -/
noncomputable def quotientDividedDerivLinear (n : ℕ) :
    (MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) →ₗ[ℚ]
      (MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) where
  toFun := quotientDividedDeriv n
  map_add' := quotientDividedDeriv_add n
  map_smul' := quotientDividedDeriv_smul n

/-- 商上的高阶乘积公式。 -/
theorem quotientDividedDeriv_mul (n : ℕ)
    (a b : MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) :
    quotientDividedDeriv n (a * b) =
      ∑ i ∈ Finset.range (n + 1),
        quotientDividedDeriv i a * quotientDividedDeriv (n - i) b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := relationIdeal) a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := relationIdeal) b
  rw [← map_mul, quotientDividedDeriv_mk,
    dividedWeightedDerivation_mul freeWeight freeWeight_mul]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [quotientDividedDeriv_mk, quotientDividedDeriv_mk, ← map_mul]

/-- 关系商上的除以阶乘 Hasse–Schmidt 结构。 -/
noncomputable def quotientHasseSchmidt :
    HasseSchmidt (MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) where
  toFun n a := quotientDividedDeriv n a
  zero_apply a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := relationIdeal) a
    rw [quotientDividedDeriv_mk]
    simp [dividedWeightedDerivation, weightedDerivationIter]
  add_apply n a b := quotientDividedDeriv_add n a b
  mul_apply n a b := quotientDividedDeriv_mul n a b

/-- 商结构的一阶部分就是商导子。 -/
theorem quotientHasseSchmidt_one_apply
    (a : MonoidAlgebra ℚ FreeMonoid2 ⧸ relationIdeal) :
    quotientHasseSchmidt.toFun 1 a = quotientDeriv a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := relationIdeal) a
  change quotientDividedDeriv 1 (Ideal.Quotient.mk relationIdeal x) =
    quotientDeriv (Ideal.Quotient.mk relationIdeal x)
  rw [quotientDividedDeriv_mk, quotientDeriv_mk]
  simp [dividedWeightedDerivation, weightedDerivationIter, derivation]

/-- 高阶算子在 `x` 上的显式取值。 -/
theorem quotientDividedDeriv_genX (n : ℕ) :
    quotientDividedDeriv n (Ideal.Quotient.mk relationIdeal
      (MonoidAlgebra.of ℚ FreeMonoid2 genX)) =
      ((n.factorial : ℚ)⁻¹) • Ideal.Quotient.mk relationIdeal
        (MonoidAlgebra.of ℚ FreeMonoid2 genX) := by
  rw [quotientDividedDeriv_mk, MonoidAlgebra.of_apply, dividedWeightedDerivation,
    LinearMap.smul_apply, weightedDerivationIter_single]
  simp only [freeWeight_genX, one_pow, mul_one]
  exact Submodule.Quotient.mk_smul relationIdeal ((n.factorial : ℚ)⁻¹)
    (MonoidAlgebra.single genX (1 : ℚ))

/-- 高阶算子在 `x` 上非零。 -/
theorem quotientDividedDeriv_genX_ne_zero (n : ℕ) :
    quotientDividedDeriv n (Ideal.Quotient.mk relationIdeal
      (MonoidAlgebra.of ℚ FreeMonoid2 genX)) ≠ 0 := by
  rw [quotientDividedDeriv_genX]
  intro h
  have hcoef : ((n.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
  have hx : Ideal.Quotient.mk relationIdeal
      (MonoidAlgebra.of ℚ FreeMonoid2 genX) = 0 := by
    by_contra hx
    exact (smul_ne_zero hcoef hx) h
  have hφ := congrArg quotientToLaurent hx
  rw [quotientToLaurent_genX, map_zero] at hφ
  exact laurent_T_one_ne_zero hφ

end FreeLogExample
end FormalDerivative
