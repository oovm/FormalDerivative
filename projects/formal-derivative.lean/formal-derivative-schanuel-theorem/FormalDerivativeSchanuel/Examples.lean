import Mathlib.RingTheory.PowerSeries.Exp

import FormalDerivativeSchanuel.Pairing

/-!
# 形式幂级数中的可实现配对 `(t, exp t)`

在形式幂级数环 `ℚ⟦t⟧` 上取普通形式导数，`y = exp t` 是单位且满足

```
D y = y,   D t = 1,
```

所以 `D t = D y / y`：`(t, exp t)` 是配对构造中的可实现配对，配对类非零。

这验证了配对层的一条正向路径，但不证明 Ax 的超越次数下界；`exp t` 在 `ℚ(t)` 上的
超越性不在本文件的结论内，Ax 证明也不得反过来依赖它。
-/

namespace FormalDerivativeSchanuel

open FormalDerivative

namespace PowerSeriesExample

open PowerSeries

/-- 形式幂级数环 `ℚ⟦t⟧`。 -/
abbrev R := PowerSeries ℚ

/-- 普通形式导数。 -/
noncomputable def D : R → R := fun f => PowerSeries.derivative f

/-- 普通形式导数是导子。 -/
theorem D_isDerivation : IsDerivation D where
  map_add := fun f g => PowerSeries.derivative.map_add f g
  map_mul := fun f g => by
    simp [D, mul_comm, add_comm]

/-- 变量 `t`。 -/
noncomputable def t : R := PowerSeries.X

/-- `exp t`，作为单位。 -/
noncomputable def y : Rˣ := (PowerSeries.isUnit_exp ℚ).unit

/-- 单位的底层元素就是 `exp t`。 -/
theorem y_val : (y : R) = PowerSeries.exp ℚ :=
  IsUnit.unit_spec (PowerSeries.isUnit_exp ℚ)

/-- `D t = 1`。 -/
theorem D_t : D t = 1 := by
  simp [D, t]

/-- `D (exp t) = exp t`。 -/
theorem D_y : D (y : R) = (y : R) := by
  rw [y_val]
  simpa [D] using PowerSeries.derivative_exp (A := ℚ)

/-- `(t, exp t)` 是配对：`D t = D y / y`。 -/
theorem pair_exp : D t = unitLogDeriv D y := by
  rw [D_t]
  unfold unitLogDeriv derivationLog
  rw [D_y, Units.mul_inv]

/-- `exp t` 是可实现单位。 -/
theorem y_mem : y ∈ realizableUnits D D_isDerivation :=
  ⟨t, pair_exp⟩

/-- `exp t` 作为可实现单位。 -/
noncomputable def yUnit : realizableUnits D D_isDerivation :=
  ⟨y, y_mem⟩

/-- `exp t` 的配对类就是 `t` 的类。 -/
theorem class_y : pairingClass D D_isDerivation yUnit =
    QuotientAddGroup.mk t :=
  pairingClass_eq_mk_of_pair (D := D) (hD := D_isDerivation) (x := t) (u := yUnit) pair_exp

/-- `t` 不是常数，因此配对类非零；这给出 `r ≥ 1` 的具体见证。 -/
theorem class_y_ne_zero : pairingClass D D_isDerivation yUnit ≠ 0 := by
  intro h
  rw [class_y] at h
  have ht : t ∈ constantSubgroup D D_isDerivation := mk_eq_zero_iff.mp h
  have hDt : D t = 0 := ht
  rw [D_t] at hDt
  exact one_ne_zero hDt

end PowerSeriesExample

end FormalDerivativeSchanuel
