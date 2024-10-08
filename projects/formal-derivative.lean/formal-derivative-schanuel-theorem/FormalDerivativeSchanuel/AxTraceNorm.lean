import FormalDerivativeSchanuel.AxDerivCompatibility
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Differential.Basic

/-!
# 迹与范数的求导公式

在有限可分模型的**正规闭包**上，把 §7 第 2 项的公式一次证完：

* `trace_deriv`：`(Tr_{E/F} z)′ = Tr_{E/F} z′`；
* `deriv_norm`：`(N_{E/F} z)′ / N_{E/F} z = Tr_{E/F} (z′ / z)`（`z ≠ 0`）。

证明结构：

1. 顶层 `N/F` 是 Galois。迹／范数由 `trace_eq_sum_automorphisms`、
   `Algebra.norm_eq_prod_automorphisms` 写成对 `Gal(N/F)` 的和／积。
2. 每个 Galois 自同构与导子交换（`AxDerivCompatibility.deriv_algHom_apply_eq`）。
   对和逐项求导得到迹求导；对积取对数导数得到范数求导。
3. 用 `Algebra.trace_trace`、`Algebra.norm_norm` 与
   `Algebra.trace_algebraMap`、`Algebra.norm_algebraMap` 把顶层公式降回 `E`：
   两者都带因子 `[N:E]`，在特征零中可消去。

这里不要求原导子 `D` 与任意导子对易；相容性只对 `F`-嵌入成立，且只证一次。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxTraceNorm

open Polynomial
open scoped Differential

section Top

variable {F E N : Type*} [Field F] [Field E] [Field N]
variable [Algebra F E] [Algebra E N] [Algebra F N] [IsScalarTower F E N]
variable [FiniteDimensional F E] [FiniteDimensional E N] [FiniteDimensional F N]
variable [IsGalois F N]
variable [Differential F] [Differential E] [Differential N]
variable [DifferentialAlgebra F E] [DifferentialAlgebra E N] [DifferentialAlgebra F N]

/-! ## 顶层：Galois 自同构与导子交换 -/

/-- Galois 自同构与导子交换。 -/
theorem deriv_galois_apply (σ : N ≃ₐ[F] N) {x : N} (hx : IsSeparable F x) :
    (σ x)′ = σ x′ :=
  AxDerivCompatibility.deriv_algHom_apply_eq (F := F) (E := N) (L := N) σ.toAlgHom hx

/-- 顶层迹与导子交换：`(Tr_{N/F} y)′ = Tr_{N/F} y′`。 -/
theorem trace_deriv_top (y : N) :
    (Algebra.trace F N y)′ = Algebra.trace F N y′ := by
  apply FaithfulSMul.algebraMap_injective F N
  have hsum := trace_eq_sum_automorphisms (K := F) (L := N) y
  have hd := congrArg (fun t : N => t′) hsum
  simp only [deriv_algebraMap, map_sum] at hd
  have hσ : ∀ σ : N ≃ₐ[F] N, (σ y)′ = σ y′ := fun σ =>
    deriv_galois_apply σ (Algebra.IsSeparable.isSeparable F y)
  simp only [hσ] at hd
  rw [← trace_eq_sum_automorphisms (K := F) (L := N) y′] at hd
  exact hd

/-- `Tr_{N/F}` 在 `E` 上等于 `[N:E]` 乘 `Tr_{E/F}`。 -/
theorem trace_top_eq_smul_trace {z : E} :
    Algebra.trace F N (algebraMap E N z) =
      Module.finrank E N • Algebra.trace F E z := by
  rw [← Algebra.trace_trace (S := E) (T := N) (x := algebraMap E N z),
    Algebra.trace_algebraMap, map_nsmul]

/-- 顶层范数：`N_{N/F}` 在 `E` 上是 `N_{E/F}` 的 `[N:E]` 次幂。 -/
theorem norm_top_eq_pow {z : E} :
    Algebra.norm F (algebraMap E N z) = (Algebra.norm F z) ^ Module.finrank E N := by
  rw [← Algebra.norm_norm (R := F) (S := E) (A := N) (a := algebraMap E N z),
    Algebra.norm_algebraMap, map_pow]

/-- 顶层对数范数求导：`(N_{N/F} y)′ / N_{N/F} y = Tr_{N/F}(y′ / y)`。 -/
theorem logDeriv_norm_top (y : N) (hy : y ≠ 0) :
    Differential.logDeriv (Algebra.norm F y) = Algebra.trace F N (y′ / y) := by
  apply FaithfulSMul.algebraMap_injective F N
  have hprod := Algebra.norm_eq_prod_automorphisms (K := F) (L := N) y
  have hd := congrArg (fun t : N => Differential.logDeriv t) hprod
  rw [Differential.logDeriv_algebraMap] at hd
  rw [Differential.logDeriv_prod (N ≃ₐ[F] N) Finset.univ (fun σ => σ y)
    (fun σ _ => by simpa using σ.injective.ne hy)] at hd
  have hσ : ∀ σ : N ≃ₐ[F] N, Differential.logDeriv (σ y) = σ (y′ / y) := by
    intro σ
    unfold Differential.logDeriv
    rw [deriv_galois_apply σ (Algebra.IsSeparable.isSeparable F y), map_div₀]
  simp only [hσ] at hd
  rw [← trace_eq_sum_automorphisms (K := F) (L := N) (y′ / y)] at hd
  exact hd

end Top

/-! ## 降回 `E` -/

/-- **迹与导子交换**：`(Tr_{E/F} z)′ = Tr_{E/F} z′`。 -/
theorem trace_deriv
    {F E N : Type*} [Field F] [Field E] [Field N]
    [Algebra F E] [Algebra E N] [Algebra F N] [IsScalarTower F E N]
    [FiniteDimensional F E] [FiniteDimensional E N] [FiniteDimensional F N]
    [IsGalois F N] [CharZero F] [Differential F] [Differential E] [Differential N]
    [DifferentialAlgebra F E] [DifferentialAlgebra E N] [DifferentialAlgebra F N]
    {z : E} :
    (Algebra.trace F E z)′ = Algebra.trace F E z′ := by
  have htop := trace_deriv_top (F := F) (N := N) (algebraMap E N z)
  have hderiv : (algebraMap E N z)′ = algebraMap E N z′ := deriv_algebraMap z
  rw [trace_top_eq_smul_trace (z := z), hderiv,
    trace_top_eq_smul_trace (z := z′), map_nsmul] at htop
  have hcast : ((Module.finrank E N : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := E) (M := N)).ne'
  have h1 : ((Module.finrank E N : ℕ) : F) * (Algebra.trace F E z)′ =
      ((Module.finrank E N : ℕ) : F) * Algebra.trace F E z′ := by
    simpa [nsmul_eq_mul] using htop
  exact mul_left_cancel₀ hcast h1

/-- **对数范数与导子交换**：`(N_{E/F} z)′ / N_{E/F} z = Tr_{E/F}(z′ / z)`。 -/
theorem logDeriv_norm
    {F E N : Type*} [Field F] [Field E] [Field N]
    [Algebra F E] [Algebra E N] [Algebra F N] [IsScalarTower F E N]
    [FiniteDimensional F E] [FiniteDimensional E N] [FiniteDimensional F N]
    [IsGalois F N] [CharZero F] [Differential F] [Differential E] [Differential N]
    [DifferentialAlgebra F E] [DifferentialAlgebra E N] [DifferentialAlgebra F N]
    {z : E} (hz : z ≠ 0) :
    Differential.logDeriv (Algebra.norm F z) = Algebra.trace F E (z′ / z) := by
  have htop := logDeriv_norm_top (F := F) (N := N) (algebraMap E N z)
    (by simpa using hz)
  rw [norm_top_eq_pow (z := z), Differential.logDeriv_pow] at htop
  have hz' : (algebraMap E N z)′ / (algebraMap E N z) = algebraMap E N (z′ / z) := by
    rw [deriv_algebraMap, map_div₀]
  rw [hz', trace_top_eq_smul_trace (z := z′ / z)] at htop
  have hcast : ((Module.finrank E N : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := E) (M := N)).ne'
  have h1 : ((Module.finrank E N : ℕ) : F) * Differential.logDeriv (Algebra.norm F z) =
      ((Module.finrank E N : ℕ) : F) * Algebra.trace F E (z′ / z) := by
    simpa [nsmul_eq_mul] using htop
  exact mul_left_cancel₀ hcast h1

/-- 对数范数求导的除法写法：`(N_{E/F} z)′ / N_{E/F} z = Tr_{E/F}(z′ / z)`。 -/
theorem deriv_norm
    {F E N : Type*} [Field F] [Field E] [Field N]
    [Algebra F E] [Algebra E N] [Algebra F N] [IsScalarTower F E N]
    [FiniteDimensional F E] [FiniteDimensional E N] [FiniteDimensional F N]
    [IsGalois F N] [CharZero F] [Differential F] [Differential E] [Differential N]
    [DifferentialAlgebra F E] [DifferentialAlgebra E N] [DifferentialAlgebra F N]
    {z : E} (hz : z ≠ 0) :
    (Algebra.norm F z)′ / Algebra.norm F z = Algebra.trace F E (z′ / z) :=
  logDeriv_norm (F := F) (E := E) (N := N) hz

end AxTraceNorm

end FormalDerivativeSchanuel
