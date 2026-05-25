import FormalDerivativeElementary.FunctionField.RiemannRochCodim
import Mathlib.RingTheory.Jacobson.Ring

/-!
# 剩余域在常数域上的有限性

`FunctionFieldRiemannRochCodim.lean` 的主定理 `riemannRochSpace_quotient_finrank_le`
把「每个位置的剩余域 `A ⧸ P` 在 `F` 上有限」作为显式假设 `hfinl` / `hfinr`。
本文件证明该假设其实自动成立，由此给出不带该假设的版本。

证明路线（两张图各自）：

1. 整数环 `A`（`ringOfIntegers F K` 或 `InfinityIntegers F K`）是仿射环
   `F[X]`（或倒数仿射环 `F[x⁻¹]`）在 `K` 中的整闭包，由
   `IsIntegralClosure.finite` 知它在该仿射环上有限；
2. 有限模的商仍是有限模，故 `A ⧸ P` 在仿射环上有限，从而是有限型；
3. 仿射环在 `F` 上有限型（`F[X]` 或 `F[x⁻¹] ≅ F[X]`），于是 `A ⧸ P`
   在 `F` 上有限型；
4. 位置 `P` 是极大理想，故 `A ⧸ P` 是域。由 Zariski 引理
   `finite_of_finite_type_of_isJacobsonRing`（`F` 是域因而是 Jacobson 环），
   有限型 + 域推出 `F`-有限。

倒数图（`infinityPolynomials` / `infinityChartField`）的隐性代数实例需要显式钉住，
故照 `FunctionFieldInfinityDegree.lean` 的方式用 `@` 传入 `infinityChart_tower F K`
及全部实例参数。

`A ⧸ P` 的域结构用 `IsField.toField` 构造（而非 `Ideal.Quotient.field`），
以便复用商环自带的 `CommRing` 实例，避免 `Algebra F (A ⧸ P)` 的实例不匹配。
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
set_option synthInstance.maxHeartbeats 800000

/-! ## 有限图表 -/

/-- 有限位置的剩余域 `O_K ⧸ P` 在常数域 `F` 上有限。 -/
theorem residueFinite_inl (Q : FinitePlace F K) :
    Module.Finite F (ringOfIntegers F K ⧸ Q.asIdeal) := by
  -- `F → F[X] → O_K` 是标量塔（`Algebra F O_K` 按定义就是复合）。
  haveI hFFXB : IsScalarTower F F[X] (ringOfIntegers F K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- 整数环在 `F[X]` 上有限。
  haveI hFin : Module.Finite F[X] (ringOfIntegers F K) :=
    IsIntegralClosure.finite (F[X]) F⟮X⟯ K (ringOfIntegers F K)
  -- 于是整数环在 `F` 上有限型。
  haveI hFT : Algebra.FiniteType F (ringOfIntegers F K) :=
    Algebra.FiniteType.trans (R := F) (S := F[X]) (A := ringOfIntegers F K)
      inferInstance inferInstance
  -- 商继承有限型，且商是域（位置是极大理想）。
  haveI hFTq : Algebra.FiniteType F (ringOfIntegers F K ⧸ Q.asIdeal) := inferInstance
  have hField : IsField (ringOfIntegers F K ⧸ Q.asIdeal) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q.asIdeal).mp
      (inferInstance : Q.asIdeal.IsMaximal)
  -- 用 `IsField.toField` 构造 `Field`，复用商环自带的 `CommRing` 实例。
  letI : Field (ringOfIntegers F K ⧸ Q.asIdeal) := hField.toField
  -- Zariski 引理：`F` 是 Jacobson 环，有限型 + 域 ⇒ 有限。
  exact finite_of_finite_type_of_isJacobsonRing F (ringOfIntegers F K ⧸ Q.asIdeal)

/-! ## 无穷远图表 -/

/-- 无穷远位置的剩余域 `O_{K,∞} ⧸ P` 在常数域 `F` 上有限。 -/
theorem residueFinite_inr (Q : InfinityPlace F K) :
    Module.Finite F (InfinityIntegers F K ⧸ Q.asIdeal) := by
  -- `F → F[x⁻¹] → O_{K,∞}` 是标量塔（`Algebra F O_{K,∞}` 按定义就是复合）。
  haveI hFAC : IsScalarTower F ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- 整数环在 `F[x⁻¹]` 上有限（显式钉住全部实例，照 `FunctionFieldInfinityDegree.lean`）。
  haveI hFin : Module.Finite ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
    @IsIntegralClosure.finite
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
      (infinityChart_tower F K)
      (inferInstance : Algebra (InfinityIntegers F K) K)
      (inferInstance : IsIntegralClosure (InfinityIntegers F K) ↥(infinityPolynomials F K) K)
      (inferInstance : Algebra ↥(infinityPolynomials F K) (InfinityIntegers F K))
      (inferInstance : IsScalarTower ↥(infinityPolynomials F K) (InfinityIntegers F K) K)
      (inferInstance : FiniteDimensional ↥(infinityChartField F K) K)
      (inferInstance : IsDomain ↥(infinityPolynomials F K))
      (inferInstance : Algebra.IsSeparable ↥(infinityChartField F K) K)
      (inferInstance : IsIntegrallyClosed ↥(infinityPolynomials F K))
      (inferInstance : IsNoetherianRing ↥(infinityPolynomials F K))
  -- 仿射环 `F[x⁻¹]` 在 `F` 上有限型（经 `F[X] ≅ F[x⁻¹]` 搬运）。
  have hFTemb : Algebra.FiniteType F ↥(infinityPolynomials F K) :=
    Algebra.FiniteType.equiv (R := F) (A := Polynomial F) (B := ↥(infinityPolynomials F K))
      (inferInstance : Algebra.FiniteType F (Polynomial F)) (infinityPolynomialsAlgEquiv F K)
  -- 于是整数环在 `F` 上有限型。
  haveI hFT : Algebra.FiniteType F (InfinityIntegers F K) :=
    Algebra.FiniteType.trans (R := F) (S := ↥(infinityPolynomials F K))
      (A := InfinityIntegers F K) hFTemb inferInstance
  -- 商继承有限型，且商是域（位置是极大理想）。
  haveI hFTq : Algebra.FiniteType F (InfinityIntegers F K ⧸ Q.asIdeal) := inferInstance
  have hField : IsField (InfinityIntegers F K ⧸ Q.asIdeal) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q.asIdeal).mp
      (inferInstance : Q.asIdeal.IsMaximal)
  -- 用 `IsField.toField` 构造 `Field`，复用商环自带的 `CommRing` 实例。
  letI : Field (InfinityIntegers F K ⧸ Q.asIdeal) := hField.toField
  -- Zariski 引理。
  exact finite_of_finite_type_of_isJacobsonRing F (InfinityIntegers F K ⧸ Q.asIdeal)

/-! ## 去掉剩余域假设的主定理 -/

/-- **Riemann–Roch 的 `codim` 步（无剩余域假设）**。

与 `riemannRochSpace_quotient_finrank_le` 相同，但 `hfinl` / `hfinr` 由
`residueFinite_inl` / `residueFinite_inr` 自动提供。 -/
theorem riemannRochSpace_quotient_finrank_le'
    (D : Place F K →₀ ℤ) (P : Place F K) (hP : 0 < D P)
    [FiniteDimensional F ↥(riemannRochSpace F K D)]
    [FiniteDimensional F ↥(riemannRochSpace F K (D - Finsupp.single P 1))] :
    Module.finrank F (↥(riemannRochSpace F K D) ⧸
        (Submodule.comap (riemannRochSpace F K D).subtype
          (riemannRochSpace F K (D - Finsupp.single P 1)))) ≤
      placeDegreeFull F K P :=
  riemannRochSpace_quotient_finrank_le (F := F) (K := K) D P hP
    (fun Q => residueFinite_inl F K Q) (fun Q => residueFinite_inr F K Q)

end

end FormalDerivative
