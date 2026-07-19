import FormalDerivativeRiemann.FunctionFieldIdealNorm
import FormalDerivativeRiemann.FunctionFieldZetaEulerGeneral
import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree
import Mathlib.FieldTheory.Finite.GaloisField

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 位置剩余域到有限扩域的代数点

闭点 `P` 的次数是其剩余域在 `F` 上的维数 `d`。在 `r` 次扩域 `L/F` 上，
剩余域 `κ(P)` 的 `F`-代数同态数为：

* `d`，若 `d ∣ r`；
* `0`，若 `d ∤ r`。

这是闭点在基变换后分裂为 `d` 个 `L`-有理点的代数计数形式。本文件同时覆盖
有限图位置与无穷远图位置，但尚未把这些同态等同于某个射影模型的点；
后一步需要具体曲线及其局部坐标。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open FunctionField FormalDerivative
open scoped BigOperators Polynomial RatFunc

/-- 一般有限剩余域到 `r` 次扩域的代数同态数。 -/
theorem card_residueAlgHom_of_finrank {F E L : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    [Field L] [Fintype L] [Algebra F L]
    (d r : ℕ) (hd : Module.finrank F E = d) (hr : Module.finrank F L = r) :
    Fintype.card (E →ₐ[F] L) = if d ∣ r then d else 0 := by
  classical
  by_cases hdr : d ∣ r
  · have hfin : Module.finrank F E ∣ Module.finrank F L := by rwa [hd, hr]
    rw [if_pos hdr, FiniteField.card_algHom_of_finrank_dvd hfin, hd]
  · have hfin : ¬ Module.finrank F E ∣ Module.finrank F L := by rwa [hd, hr]
    have hempty : IsEmpty (E →ₐ[F] L) := by
      rw [← not_nonempty_iff]
      intro hne
      exact hfin (FiniteField.nonempty_algHom_iff_finrank_dvd.mp hne)
    rw [if_neg hdr]
    exact Fintype.card_eq_zero

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  (L : Type*) [Field L] [Fintype L] [Algebra F L]

/-- 有限位置剩余域的代数点个数。 -/
noncomputable def finiteResiduePoints (Q : FinitePlace F K) : ℕ := by
  classical
  haveI : Module.Finite F (ringOfIntegers F K ⧸ Q.asIdeal) :=
    idealQuotient_finiteDimensional F K Q.asIdeal Q.ne_bot
  haveI := Module.finite_of_finite F (M := ringOfIntegers F K ⧸ Q.asIdeal)
  exact Nat.card ((ringOfIntegers F K ⧸ Q.asIdeal) →ₐ[F] L)

/-- 无穷远位置剩余域的代数点个数。 -/
noncomputable def infinityResiduePoints (Q : InfinityPlace F K) : ℕ := by
  classical
  haveI : Module.Finite F (InfinityIntegers F K ⧸ Q.asIdeal) :=
    infinityIdealQuotient_finiteDimensional F K Q.asIdeal Q.ne_bot
  haveI := Module.finite_of_finite F (M := InfinityIntegers F K ⧸ Q.asIdeal)
  exact Nat.card ((InfinityIntegers F K ⧸ Q.asIdeal) →ₐ[F] L)

/-- 有限位置的剩余代数点数在 `d ∣ r` 时为 `d`，否则为零。 -/
theorem finiteResiduePoints_eq (r : ℕ) (hr : Module.finrank F L = r)
    (Q : FinitePlace F K) :
    finiteResiduePoints F K L Q =
      if placeDegree F K Q ∣ r then placeDegree F K Q else 0 := by
  classical
  haveI : Q.asIdeal.IsMaximal := Q.isMaximal
  letI : Field (ringOfIntegers F K ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  haveI : Module.Finite F (ringOfIntegers F K ⧸ Q.asIdeal) :=
    idealQuotient_finiteDimensional F K Q.asIdeal Q.ne_bot
  haveI := Module.finite_of_finite F (M := ringOfIntegers F K ⧸ Q.asIdeal)
  haveI : Fintype (ringOfIntegers F K ⧸ Q.asIdeal) := Fintype.ofFinite _
  rw [finiteResiduePoints, Nat.card_eq_fintype_card]
  exact card_residueAlgHom_of_finrank (placeDegree F K Q) r rfl hr

/-- 无穷远位置的剩余代数点数在 `d ∣ r` 时为 `d`，否则为零。 -/
theorem infinityResiduePoints_eq (r : ℕ) (hr : Module.finrank F L = r)
    (Q : InfinityPlace F K) :
    infinityResiduePoints F K L Q =
      if infinityDegree F K Q ∣ r then infinityDegree F K Q else 0 := by
  classical
  haveI : Q.asIdeal.IsMaximal := Q.isMaximal
  letI : Field (InfinityIntegers F K ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  haveI : Module.Finite F (InfinityIntegers F K ⧸ Q.asIdeal) :=
    infinityIdealQuotient_finiteDimensional F K Q.asIdeal Q.ne_bot
  haveI := Module.finite_of_finite F (M := InfinityIntegers F K ⧸ Q.asIdeal)
  haveI : Fintype (InfinityIntegers F K ⧸ Q.asIdeal) := Fintype.ofFinite _
  rw [infinityResiduePoints, Nat.card_eq_fintype_card]
  exact card_residueAlgHom_of_finrank (infinityDegree F K Q) r rfl hr

/-- 位置模型在第 `r` 层的代数点总数。只有 `d ∣ r` 的闭点出现，
每个这样的位置贡献 `d` 个剩余域同态。 -/
noncomputable def placeModelPointCount (r : ℕ) : ℕ :=
  ∑ d ∈ r.divisors,
    ((∑ Q : placesOfDegree F K d, finiteResiduePoints F K L Q) +
      ∑ Q : infinityZeroPlacesOfDegree F K d, infinityResiduePoints F K L Q)

/-- 位置模型点数等于 `Σ_{d∣r} d · #P_d`。 -/
theorem placeModelPointCount_eq_sum_divisors {r : ℕ}
    (hr : Module.finrank F L = r) :
    placeModelPointCount F K L r =
      ∑ d ∈ r.divisors, d * placeCount F K d := by
  unfold placeModelPointCount
  apply Finset.sum_congr rfl
  intro d hd
  have hdr : d ∣ r := (Nat.mem_divisors.mp hd).1
  have hf : ∀ Q : placesOfDegree F K d, finiteResiduePoints F K L Q = d := by
    intro Q
    rw [finiteResiduePoints_eq F K L r hr, Q.property, if_pos hdr]
  have hi : ∀ Q : infinityZeroPlacesOfDegree F K d,
      infinityResiduePoints F K L Q = d := by
    intro Q
    rw [infinityResiduePoints_eq F K L r hr, Q.property.2, if_pos hdr]
  simp_rw [hf, hi]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [placeCount, Nat.mul_add]
  push_cast
  ring

/-- Euler 对数导数系数就是位置模型在第 `r` 层的点数。 -/
theorem eulerB_eq_placeModelPointCount {r : ℕ} (hr : 1 ≤ r)
    (hfin : Module.finrank F L = r) :
    eulerB F K r = (placeModelPointCount F K L r : ℂ) := by
  rw [eulerB, placeModelPointCount_eq_sum_divisors F K L hfin]
  push_cast
  rfl

end GeneralFunctionField
end FormalDerivativeRiemann
