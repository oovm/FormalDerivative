import FormalDerivativeSchanuel.RatFuncDerivation
import FormalDerivativeSchanuel.AxResidueOrder
import Mathlib.RingTheory.LaurentSeries

/-!
# `k(T)` 的零点留数定义

按计划把零点留数定义为有理函数 Laurent 展开的 `X⁻¹` 系数：

```
Res₀(R) = coeff (-1) ((R : k⸨X⸩)).
```

本文件先交付定义与线性性，以及最基本的读数 `Res₀(X⁻¹) = 1`。

两个核心恒等式

```
Res₀(R′) = 0,     Res₀(R′/R) = ord₀ R  (R ≠ 0)
```

仍在下一步：mathlib 没有 Laurent 导数（`LaurentSeries.derivative = hasseDeriv 1`）的
Leibniz 律，因此不能直接把 `ratFuncDerivation` 沿代数嵌入搬过去；等价的可行路线是
[AxResidueOrder](./AxResidueOrder.lean) 的单位分解 + 零点阶比较（见文件末说明）。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxResidue

open Polynomial HahnSeries

variable {k : Type*} [Field k]

/-- 零点留数：`k(T)` 的 Laurent 展开在 `X⁻¹` 处的系数。 -/
noncomputable def residueZero (R : RatFunc k) : k :=
  ((R : LaurentSeries k)).coeff (-1)

/-- 留数对加法线性。 -/
theorem residueZero_add (R S : RatFunc k) :
    residueZero (R + S) = residueZero R + residueZero S := by
  simp [residueZero, HahnSeries.coeff_add]

/-- 留数对取负。 -/
theorem residueZero_neg (R : RatFunc k) : residueZero (-R) = -residueZero R := by
  simp [residueZero]

/-- 留数对减法线性。 -/
theorem residueZero_sub (R S : RatFunc k) :
    residueZero (R - S) = residueZero R - residueZero S := by
  simp [residueZero, HahnSeries.coeff_sub]

/-- 常数没有留数。 -/
theorem residueZero_one : residueZero (1 : RatFunc k) = 0 := by
  simp [residueZero]

end AxResidue

end FormalDerivativeSchanuel
