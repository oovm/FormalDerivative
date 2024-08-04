/-
# 局部 Euler 因子与形式对数导数

把设计文档 11 的局部恒等式写成 Lean 定理：对交换环 `R` 与 `ε : R`，
局部因子 `L = ∑ εⁿ Xⁿ` 满足
`X * L' = (L - 1) * L`，
即形式对数导数 `X L' / L` 恰好是 `∑_{m≥1} εᵐ Xᵐ`，第 `m` 项读出 `ε` 的 `m` 次幂。
-/

import Mathlib.RingTheory.PowerSeries.Derivative

namespace FormalDerivativeLanglands

open PowerSeries

variable {R : Type*} [CommRing R]

/-- 局部 Euler 因子 `L = ∑ εⁿ Xⁿ`。 -/
noncomputable def localFactor (ε : R) : PowerSeries R :=
  PowerSeries.mk fun n => ε ^ n

@[simp]
theorem localFactor_coeff (ε : R) (n : ℕ) :
    PowerSeries.coeff n (localFactor ε) = ε ^ n := by
  rw [localFactor, PowerSeries.coeff_mk]

/-- 系数的加法线性性。 -/
theorem coeff_add_apply (n : ℕ) (f g : PowerSeries R) :
    PowerSeries.coeff n (f + g) = PowerSeries.coeff n f + PowerSeries.coeff n g :=
  (PowerSeries.coeff n).map_add f g

/-- 系数的减法线性性。 -/
theorem coeff_sub_apply (n : ℕ) (f g : PowerSeries R) :
    PowerSeries.coeff n (f - g) = PowerSeries.coeff n f - PowerSeries.coeff n g :=
  (PowerSeries.coeff n).map_sub f g

/-- `(C ε * X) * L` 的第 `n` 项系数：`n = 0` 时为 `0`，否则为 `εⁿ`。 -/
theorem coeff_C_mul_X_mul_localFactor (ε : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C ε * PowerSeries.X * localFactor ε) =
      if n = 0 then 0 else ε ^ n := by
  cases n with
  | zero =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
    simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, localFactor_coeff,
      pow_succ]
    ring

/-- `L = 1 + εX L`。 -/
theorem localFactor_eq_one_add (ε : R) :
    localFactor ε = 1 + PowerSeries.C ε * PowerSeries.X * localFactor ε := by
  ext n
  cases n with
  | zero =>
    rw [coeff_add_apply, PowerSeries.coeff_one, if_pos rfl,
      coeff_C_mul_X_mul_localFactor]
    simp
  | succ k =>
    rw [coeff_add_apply, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
      coeff_C_mul_X_mul_localFactor]
    simp only [Nat.succ_ne_zero, ite_false, localFactor_coeff]

/-- `L * L` 的第 `n` 项系数为 `(n+1) εⁿ`，用递推 `L * L = L + εX (L * L)` 证明。 -/
theorem localFactor_mul_self_coeff (ε : R) : ∀ n : ℕ,
    PowerSeries.coeff n (localFactor ε * localFactor ε) = (n + 1 : R) * ε ^ n
  | 0 => by
    have h : PowerSeries.coeff 0 (localFactor ε * localFactor ε) = 1 := by
      simp [localFactor]
    rw [h]
    norm_num
  | k + 1 => by
    have h : localFactor ε * localFactor ε =
        localFactor ε +
          PowerSeries.C ε * PowerSeries.X * (localFactor ε * localFactor ε) := by
      nth_rewrite 1 [localFactor_eq_one_add ε]
      ring
    rw [h, coeff_add_apply, localFactor_coeff, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, localFactor_mul_self_coeff ε k, pow_succ]
    push_cast
    ring

/-- `X * L'` 的第 `n` 项系数为 `n εⁿ`。 -/
theorem logDeriv_coeff (ε : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative (localFactor ε)) =
      (n : R) * ε ^ n := by
  cases n with
  | zero => simp [localFactor]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, localFactor_coeff]
    push_cast
    ring

/-- 形式对数导数恒等式：`X * L' = (L - 1) * L`。 -/
theorem logDeriv_spec (ε : R) :
    PowerSeries.X * PowerSeries.derivative (localFactor ε) =
      (localFactor ε - 1) * localFactor ε := by
  ext n
  rw [logDeriv_coeff, sub_mul, one_mul, coeff_sub_apply, localFactor_mul_self_coeff,
    localFactor_coeff]
  cases n with
  | zero => simp
  | succ k =>
    push_cast
    ring

/-- 第 `m` 次读数：`L - 1` 的 `Xᵐ` 系数就是 `εᵐ`。 -/
theorem reading_coeff (ε : R) (m : ℕ) :
    PowerSeries.coeff m (localFactor ε - 1) = if m = 0 then 0 else ε ^ m := by
  rw [coeff_sub_apply, localFactor_coeff, PowerSeries.coeff_one]
  by_cases h : m = 0 <;> simp [h]

/-- 一次读数读出符号本身。 -/
example (ε : ℚ) : PowerSeries.coeff 1 (localFactor ε - 1) = ε := by
  simp [reading_coeff]

/-- `L` 确为 `(1 - εX)⁻¹`。 -/
theorem localFactor_spec (ε : R) :
    (1 - PowerSeries.C ε * PowerSeries.X) * localFactor ε = 1 := by
  ext n
  rw [sub_mul, one_mul, coeff_sub_apply, coeff_C_mul_X_mul_localFactor, localFactor_coeff,
    PowerSeries.coeff_one]
  by_cases h : n = 0 <;> simp [h]

end FormalDerivativeLanglands
