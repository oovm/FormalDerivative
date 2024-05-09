import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.ZMod.Basic

import FormalDerivativeSchanuel.Pairing

/-!
# 常数核的域间差异：特征零与特征 `p`

在形式幂级数环上取普通形式导数：

* 特征零系数域：导数为零的幂级数必为常数幂级数，故常数核就是系数域；
* 特征 `p` 系数域：`1 + t^p` 是单位、导数却为零，给出非平凡的常数单位。

这直接说明 Ax 下界中的“常数域”与 `+1` 项为何不能无条件迁移到正特征；
正特征只作为边界反例，不声称 Ax 定理在正特征有替代形式。
-/

namespace FormalDerivativeSchanuel

open FormalDerivative
open PowerSeries

/-! ## 特征零：零导数幂级数是常数幂级数 -/

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- 特征零下，导数为零的幂级数等于其常数项。 -/
theorem eq_C_constantCoeff_of_derivative_eq_zero {f : PowerSeries K}
    (hf : PowerSeries.derivative f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
      have h := congrArg (fun g : PowerSeries K => PowerSeries.coeff n g) hf
      rw [PowerSeries.coeff_derivative, map_zero] at h
      have hc : ((n : K) + 1) ≠ 0 := by
        have h' : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simpa using h'
      have hz : PowerSeries.coeff (n + 1) f = 0 :=
        (mul_eq_zero.mp h).resolve_right hc
      rw [hz]
      simp

end CharZero

/-! ## 特征 `p`：非平凡的零导数单位 -/

section CharP

variable (p : ℕ) [hp : Fact p.Prime]

/-- 系数环 `ZMod p` 上的形式幂级数环。 -/
abbrev R (p : ℕ) := PowerSeries (ZMod p)

/-- 普通形式导数。 -/
noncomputable def D (p : ℕ) : R p → R p := fun f => PowerSeries.derivative f

/-- 普通形式导数是导子。 -/
theorem D_isDerivation (p : ℕ) : IsDerivation (D p) where
  map_add := fun f g => PowerSeries.derivative.map_add f g
  map_mul := fun f g => by
    simp [D, mul_comm, add_comm]

/-- 特征 `p` 的候选常数单位 `1 + t^p`。 -/
noncomputable def yBase (p : ℕ) : R p := 1 + PowerSeries.X ^ p

/-- `t^p` 的常数项为零。 -/
theorem constantCoeff_X_pow (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.constantCoeff (PowerSeries.X ^ p : R p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_X_pow]
  have hp0 : (0 : ℕ) ≠ p := fun h => hp.out.ne_zero h.symm
  simp [hp0]

/-- `1 + t^p` 的常数项为 `1`。 -/
theorem constantCoeff_yBase (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.constantCoeff (yBase p) = 1 := by
  rw [yBase, map_add, map_one, constantCoeff_X_pow p, add_zero]

/-- `1 + t^p` 是单位。 -/
theorem yBase_isUnit (p : ℕ) [hp : Fact p.Prime] : IsUnit (yBase p) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_yBase p]
  exact isUnit_one

/-- 特征 `p` 的非平凡零导数单位。 -/
noncomputable def y (p : ℕ) [hp : Fact p.Prime] : (R p)ˣ :=
  (yBase_isUnit p).unit

/-- 单位的底层元素是 `1 + t^p`。 -/
theorem y_val (p : ℕ) [hp : Fact p.Prime] : (y p : R p) = yBase p :=
  IsUnit.unit_spec (yBase_isUnit p)

/-- `D (1 + t^p) = 0`：正特征下导数丢失了 `t^p` 方向。 -/
theorem D_y (p : ℕ) [hp : Fact p.Prime] : D p (y p : R p) = 0 := by
  rw [y_val, yBase]
  change PowerSeries.derivative (1 + PowerSeries.X ^ p) = 0
  rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X_pow]
  rw [ZMod.natCast_self]
  simp

/-- `1 + t^p` 不是常数幂级数。 -/
theorem y_ne_one (p : ℕ) [hp : Fact p.Prime] : (y p : R p) ≠ 1 := by
  intro h
  have hc := congrArg (fun f : R p => PowerSeries.coeff p f) h
  rw [y_val, yBase] at hc
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow, hp.out.ne_zero] at hc

/-- `1 + t^p` 属于常数单位子群。 -/
theorem y_mem_constantUnits (p : ℕ) [hp : Fact p.Prime] :
    y p ∈ constantUnits (D p) (D_isDerivation p) :=
  D_y p

/-- 常数单位子群在正特征下非平凡。 -/
theorem constantUnits_ne_bot (p : ℕ) [hp : Fact p.Prime] :
    constantUnits (D p) (D_isDerivation p) ≠ ⊥ := by
  intro h
  have hy : y p ∈ (⊥ : Subgroup ((R p)ˣ)) := by
    rw [← h]
    exact D_y p
  have hone : y p = 1 := Subgroup.mem_bot.mp hy
  exact y_ne_one p (congrArg (fun u : (R p)ˣ => (u : R p)) hone)

/-- `1 + t^p` 作为可实现单位。 -/
theorem y_mem_realizable (p : ℕ) [hp : Fact p.Prime] :
    y p ∈ realizableUnits (D p) (D_isDerivation p) := by
  refine ⟨0, ?_⟩
  rw [(D_isDerivation p).map_zero]
  unfold unitLogDeriv derivationLog
  rw [D_y]
  simp

/-- `1 + t^p` 的可实现单位包装。 -/
noncomputable def yUnit (p : ℕ) [hp : Fact p.Prime] :
    realizableUnits (D p) (D_isDerivation p) :=
  ⟨y p, y_mem_realizable p⟩

/-- 该单位的配对类为零：`(0, 1 + t^p)` 是配对。 -/
theorem y_class_zero (p : ℕ) [hp : Fact p.Prime] :
    pairingClass (D p) (D_isDerivation p) (yUnit p) = 0 :=
  (pairingClass_eq_zero_iff (D p) (D_isDerivation p) (yUnit p)).mpr (D_y p)

/-- 特征 `p` 下，零导数单位不必是常数幂级数。 -/
theorem y_ne_constantSeries (p : ℕ) [hp : Fact p.Prime] :
    (y p : R p) ≠
      PowerSeries.C (PowerSeries.constantCoeff (y p : R p)) := by
  have hcoeff : PowerSeries.constantCoeff (y p : R p) = 1 := by
    rw [y_val, constantCoeff_yBase]
  rw [hcoeff]
  simpa using y_ne_one p

end CharP

end FormalDerivativeSchanuel
