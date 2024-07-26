import Mathlib.FieldTheory.Differential.Basic

import FormalDerivativeSchanuel.ConstantField
import FormalDerivativeSchanuel.RelationRank

/-!
# `n = 1` Ax：`D` 在多项式像上是 `Dy` 倍形式导数（B2 第一块基石）

忠实 Ax 形式的 `n = 1` 证明需要一个桥：对常数域 `C = ker D` 上的多项式 `p`，

```
D (aeval y p) = aeval y (p′) · D y.
```

即 `D` 在"以 `y` 为自变量"的多项式上等于 `Dy` 倍形式导数。技术手段：把裸导子 `D`
提升为 `Derivation ℤ K K`（`derivInt`），给常数域 `C` 取平凡 `Differential`、
把 `K` 的 `Differential` 取为 `derivInt`，于是 `DifferentialAlgebra C K` 成立；
再用 mathlib 的 `Differential.deriv_aeval_eq`：其系数项 `mapCoeffs p` 因 `C` 上导数为零而消失，
只剩 `aeval y (p′) · y′`。

这是 B2 的起点；后续的分式域桥（`C(y)` 上的商法则）与 minpoly 系数计数在此之上展开。
-/

set_option linter.style.haveILetI false

namespace FormalDerivativeSchanuel

namespace AxN1

open Polynomial
open FormalDerivative

variable {K : Type*} [Field K] [CharZero K]

/-- 把裸导子 `D` 提升为整系数线性导子 `Derivation ℤ K K`。 -/
noncomputable def derivInt (D : K → K) (hD : IsDerivation D) : Derivation ℤ K K where
  toFun := D
  map_add' := hD.map_add
  map_smul' := by
    intro n x
    show D (n • x) = n • D x
    rw [zsmul_eq_mul, hD.map_mul, derivation_intCast hD n, zero_mul, zero_add, zsmul_eq_mul]
  map_one_eq_zero' := hD.map_one
  leibniz' := by
    intro a b
    show D (a * b) = a • D b + b • D a
    rw [hD.map_mul]; simp only [smul_eq_mul]; ring

/-- 桥：`D (p(y)) = p′(y) · D y`，其中 `p` 的系数在常数域 `C = ker D` 中。 -/
theorem polynomial_bridge (D : K → K) (hD : IsDerivation D) (y : K)
    (p : (constantSubfield D hD)[X]) :
    D (aeval y p) = aeval y (derivative p) * D y := by
  let C := constantSubfield D hD
  letI : Differential C := ⟨0⟩
  letI : Differential K := ⟨derivInt D hD⟩
  haveI : DifferentialAlgebra C K := by
    refine ⟨fun a => ?_⟩
    show Differential.deriv (R := K) (algebraMap C K a)
      = algebraMap C K (Differential.deriv (R := C) a)
    have hR : algebraMap C K (Differential.deriv (R := C) a) = 0 := by
      rw [show Differential.deriv (R := C) a = 0 from rfl, map_zero]
    rw [hR]
    show D (algebraMap C K a) = 0
    rw [show algebraMap C K a = ((a : C) : K) from rfl]
    exact mem_constantSubfield.mp a.2
  have h := Differential.deriv_aeval_eq (A := C) (R := K) y p
  have hmc : Differential.mapCoeffs (A := C) p = 0 := by
    ext i
    rw [Differential.coeff_mapCoeffs]
    rfl
  rw [hmc, map_zero, zero_add] at h
  exact h

end AxN1

end FormalDerivativeSchanuel
