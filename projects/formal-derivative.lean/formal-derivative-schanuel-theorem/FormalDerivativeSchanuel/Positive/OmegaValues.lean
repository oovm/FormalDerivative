import Mathlib.RingTheory.HahnSeries.Multiplication

import FormalDerivativeSchanuel.Positive.OmegaProduct

/-!
# Ω 因子的非零性（25 号 · 第 2 步·下，q = 2）

交付：
* `θ·u^m = u^{m−1}`；
* `u^k ≠ 1`（`k ≠ 0`），用常数项判定；
* 每个 Ω 因子 `1 − θ·u^m ≠ 0`（`m ≥ 2`），故部分乘积 `ω_N ≠ 0`；
* `θ^{2^m} ≠ θ`（`m ≥ 1`），由 `−1` 处系数判定 —— 这**无条件**地在 `θ = θ∞`
  处给出 `carlitzD ≠ 0` 与 Carlitz 指数函数方程，此前只在假设 `hD` 下成立。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

/-- `θ·u^m = u^{m−1}`（`m ≥ 1`）。 -/
theorem thetaInf_mul_uInf_pow (m : ℕ) (hm : 1 ≤ m) :
    thetaInf * uInf ^ m = uInf ^ (m - 1) := by
  rw [thetaInf]
  cases m with
  | zero => omega
  | succ k =>
      rw [Nat.succ_sub_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ uInf_ne_zero, one_mul]

/-- `u^k ≠ 1`（`k ≠ 0`）：`u^k` 的常数项为零。 -/
theorem uInf_pow_ne_one (k : ℕ) (hk : k ≠ 0) : (uInf ^ k : KInf) ≠ 1 := by
  intro h
  have hc : (uInf ^ k : KInf).coeff (0 : ℤ) = (1 : KInf).coeff (0 : ℤ) := by rw [h]
  rw [uInf_pow, HahnSeries.coeff_single, HahnSeries.coeff_one] at hc
  have hk0 : ¬((0 : ℤ) = (k : ℤ)) := by
    intro e
    exact hk (by exact_mod_cast e.symm)
  rw [if_neg hk0, if_pos rfl] at hc
  exact zero_ne_one hc

/-- 每个 Ω 因子非零：`1 − θ·u^m ≠ 0`（`m ≥ 2`）。 -/
theorem one_sub_theta_mul_uInf_pow_ne_zero (m : ℕ) (hm : 2 ≤ m) :
    1 - thetaInf * uInf ^ m ≠ 0 := by
  rw [thetaInf_mul_uInf_pow m (by omega)]
  intro h
  have h' : (uInf ^ (m - 1) : KInf) = 1 := (sub_eq_zero.mp h).symm
  exact uInf_pow_ne_one (m - 1) (by omega) h'

/-- 部分乘积非零：`ω_N ≠ 0`。 -/
theorem omegaPart_ne_zero (N : ℕ) : omegaPart N ≠ 0 := by
  unfold omegaPart
  rw [Finset.prod_ne_zero_iff]
  intro j _
  apply one_sub_theta_mul_uInf_pow_ne_zero
  have h : 1 < 2 ^ (j + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  omega

/-- `θ^{2^m} = single (−2^m) 1`。 -/
theorem thetaInf_pow_eq (m : ℕ) :
    thetaInf ^ (2 ^ m) = HahnSeries.single (-(2 ^ m : ℤ)) (1 : ZMod 2) := by
  rw [thetaInf_eq_single, HahnSeries.single_pow]
  simp [nsmul_eq_mul]

/-- `θ^{2^m} ≠ θ`（`m ≥ 1`）：由 `−1` 处系数判定。 -/
theorem thetaInf_pow_ne (m : ℕ) (hm : 1 ≤ m) : thetaInf ^ (2 ^ m) ≠ thetaInf := by
  intro h
  have hc := congrArg (fun x : KInf => x.coeff (-1 : ℤ)) h
  rw [thetaInf_pow_eq, thetaInf_eq_single, HahnSeries.coeff_single,
    HahnSeries.coeff_single] at hc
  have hne : ¬((-1 : ℤ) = -(2 ^ m : ℤ)) := by
    intro e
    have h2 : (2 : ℤ) ^ m = 1 := by omega
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1, pow_succ] at h2
    have hpos : (0 : ℤ) < 2 ^ (m - 1) := pow_pos (by norm_num) _
    nlinarith
  rw [if_neg hne, if_pos rfl] at hc
  exact zero_ne_one hc

end Omega
end Positive
end FormalDerivativeSchanuel
