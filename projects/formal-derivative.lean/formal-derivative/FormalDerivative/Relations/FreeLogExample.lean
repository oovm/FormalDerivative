import Mathlib.RingTheory.Ideal.Quotient.Basic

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

end FreeLogExample
end FormalDerivative
