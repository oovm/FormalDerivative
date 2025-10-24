import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.PowerSeries.Basic

import FormalDerivativeSchanuel.Positive.OmegaSeries
import FormalDerivativeSchanuel.Positive.OmegaPoly
import FormalDerivativeSchanuel.Positive.OmegaCarlitz

/-!
# 系数逐项平方与 `Ω` 的二次恒等式（25 号 · Frobenius 扭转的系数层，q = 2）

对幂级数 `f = Σ c_k t^k`，记 `sqCoeff f := Σ c_k² t^k`（特征 2 下它保持乘法）。
有限层有精确恒等式

`(1 − t·u²)·sqCoeff Ω_N = Ω_{N+1}`，

因为 `sqCoeff (1 − t·u^{2^i}) = 1 − t·u^{2^{i+1}}`。取 `t^{k+1}` 系数：

`c_{N,k+1}² − u²·c_{N,k}² = c_{N+1,k+1}`。

令 `N → ∞`（`c_{N,k} → a_k := omegaCoeff k`）得**系数扭转恒等式**

`a_{k+1}² − u²·a_k² = a_{k+1}`。

这是下一步在半整数 Hahn 扩域中证明 `Ω^{(-1)} = (t − θ)Ω` 的唯一算术输入：
在特征 2 的域中平方映射单射，故 `a_{k+1} − u·a_k` 是 `a_{k+1}` 的唯一平方根。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology

/-! ## 系数逐项平方 -/

/-- 系数逐项平方 `Σ c_k t^k ↦ Σ c_k² t^k`。 -/
noncomputable def sqCoeff (f : PowerSeries KInf) : PowerSeries KInf :=
  PowerSeries.mk fun k => (PowerSeries.coeff k f) ^ 2

@[simp]
theorem coeff_sqCoeff (f : PowerSeries KInf) (k : ℕ) :
    PowerSeries.coeff k (sqCoeff f) = (PowerSeries.coeff k f) ^ 2 :=
  PowerSeries.coeff_mk k _

/-- 特征 2 下 `sqCoeff` 保乘法。 -/
theorem sqCoeff_mul (f g : PowerSeries KInf) :
    sqCoeff (f * g) = sqCoeff f * sqCoeff g := by
  apply PowerSeries.ext
  intro k
  rw [coeff_sqCoeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, CharTwo.sum_sq]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_pow, coeff_sqCoeff, coeff_sqCoeff]

/-- 常数：`sqCoeff 1 = 1`。 -/
@[simp]
theorem sqCoeff_one : sqCoeff (1 : PowerSeries KInf) = 1 := by
  apply PowerSeries.ext
  intro k
  simp [coeff_sqCoeff]

/-- 线性因子：`sqCoeff (1 − C c·X) = 1 − C (c²)·X`。 -/
theorem sqCoeff_one_sub_C_mul_X (c : KInf) :
    sqCoeff (1 - PowerSeries.C c * PowerSeries.X)
      = 1 - PowerSeries.C (c ^ 2) * PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [coeff_sqCoeff]
  rcases n with _ | n
  · simp
  · rcases n with _ | n
    · have h1 : PowerSeries.coeff 1 (1 - PowerSeries.C c * PowerSeries.X : PowerSeries KInf)
          = -c := by
        rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        rw [if_neg (by norm_num : ¬ (1 : ℕ) = 0), if_pos rfl]
        ring
      have h2 : PowerSeries.coeff 1
          (1 - PowerSeries.C (c ^ 2) * PowerSeries.X : PowerSeries KInf) = -(c ^ 2) := by
        rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        rw [if_neg (by norm_num : ¬ (1 : ℕ) = 0), if_pos rfl]
        ring
      rw [h1, h2]
      rw [show (-c) ^ 2 = c ^ 2 by ring]
      exact (CharTwo.neg_eq (c ^ 2)).symm
    · have h1 : PowerSeries.coeff (n + 1 + 1)
          (1 - PowerSeries.C c * PowerSeries.X : PowerSeries KInf) = 0 := by
        rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        rw [if_neg (by omega : ¬ (n + 1 + 1 = 0)),
          if_neg (by omega : ¬ (n + 1 + 1 = 1))]
        ring
      have h2 : PowerSeries.coeff (n + 1 + 1)
          (1 - PowerSeries.C (c ^ 2) * PowerSeries.X : PowerSeries KInf) = 0 := by
        rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        rw [if_neg (by omega : ¬ (n + 1 + 1 = 0)),
          if_neg (by omega : ¬ (n + 1 + 1 = 1))]
        ring
      rw [h1, h2]
      simp

/-! ## 有限层的平方恒等式 -/

/-- `Ω_N` 的幂级数版本。 -/
noncomputable def omegaPS (N : ℕ) : PowerSeries KInf := (omegaPoly N : PowerSeries KInf)

/-- `Ω_N` 的系数与多项式层一致。 -/
theorem coeff_omegaPS (N k : ℕ) :
    PowerSeries.coeff k (omegaPS N) = (omegaPoly N).coeff k := by
  rw [omegaPS, Polynomial.coeff_coe]

/-- 多项式层的递推（提升到幂级数）。 -/
theorem omegaPoly_coe_succ (N : ℕ) :
    ((omegaPoly (N + 1) : Polynomial KInf) : PowerSeries KInf)
      = ((omegaPoly N : Polynomial KInf) : PowerSeries KInf)
        * (1 - PowerSeries.C (uInf ^ (2 ^ (N + 1))) * PowerSeries.X) := by
  rw [omegaPoly, Finset.prod_range_succ, Polynomial.coe_mul, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  rw [omegaPoly]

/-- 递推：`Ω_{N+1} = Ω_N·(1 − t·u^{2^{N+1}})`。 -/
theorem omegaPS_succ (N : ℕ) :
    omegaPS (N + 1)
      = omegaPS N * (1 - PowerSeries.C (uInf ^ (2 ^ (N + 1))) * PowerSeries.X) := by
  rw [omegaPS]
  exact omegaPoly_coe_succ N

/-- 指数恒等式：`(u^{2^{N+1}})² = u^{2^{N+2}}`。 -/
theorem uInf_pow_two_pow_sq (N : ℕ) :
    (uInf ^ (2 ^ (N + 1))) ^ 2 = uInf ^ (2 ^ (N + 2)) := by
  rw [← pow_mul]
  congr 1

/-- **有限层平方恒等式**：`(1 − t·u²)·sqCoeff Ω_N = Ω_{N+1}`。 -/
theorem one_sub_C_sq_X_mul_sqCoeff (N : ℕ) :
    (1 - PowerSeries.C (uInf ^ 2) * PowerSeries.X) * sqCoeff (omegaPS N)
      = omegaPS (N + 1) := by
  induction N with
  | zero =>
      have h0 : omegaPS 0 = 1 := by
        rw [omegaPS, omegaPoly]
        simp
      rw [h0, sqCoeff_one, mul_one, omegaPS, omegaPoly]
      simp
  | succ N ih =>
      rw [omegaPS_succ, sqCoeff_mul, sqCoeff_one_sub_C_mul_X, uInf_pow_two_pow_sq,
        ← mul_assoc, ih, ← omegaPS_succ]

/-- 取 `t^{k+1}` 系数得到的有限层恒等式。 -/
theorem coeff_sq_identity (N k : ℕ) :
    (PowerSeries.coeff (k + 1) (omegaPS N)) ^ 2
        - uInf ^ 2 * (PowerSeries.coeff k (omegaPS N)) ^ 2
      = PowerSeries.coeff (k + 1) (omegaPS (N + 1)) := by
  have h := congrArg (PowerSeries.coeff (k + 1)) (one_sub_C_sq_X_mul_sqCoeff N)
  have h' : PowerSeries.coeff (k + 1)
        ((1 - PowerSeries.C (uInf ^ 2) * PowerSeries.X) * sqCoeff (omegaPS N))
      = (PowerSeries.coeff (k + 1) (omegaPS N)) ^ 2
        - uInf ^ 2 * (PowerSeries.coeff k (omegaPS N)) ^ 2 := by
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.X_mul, PowerSeries.coeff_succ_mul_X, coeff_sqCoeff, coeff_sqCoeff]
  rw [h'] at h
  exact h

/-! ## 取极限：系数扭转恒等式 -/

/-- 系数序列 `coeff k Ω_N` 趋于 `omegaCoeff k`。 -/
theorem tendsto_coeff_omegaPS (k : ℕ) :
    Tendsto (fun N => PowerSeries.coeff k (omegaPS N)) atTop (𝓝 (omegaCoeff k)) := by
  have h : (fun N => PowerSeries.coeff k (omegaPS N))
      = fun N => (omegaPoly N).coeff k := by
    funext N
    exact coeff_omegaPS N k
  rw [h]
  exact tendsto_omegaCoeff k

/-- **系数扭转恒等式**：`a_{k+1}² − u²·a_k² = a_{k+1}`。 -/
theorem omegaCoeff_twist_coeff (k : ℕ) :
    omegaCoeff (k + 1) ^ 2 - uInf ^ 2 * omegaCoeff k ^ 2 = omegaCoeff (k + 1) := by
  have h1 : Tendsto (fun N => (PowerSeries.coeff (k + 1) (omegaPS N)) ^ 2) atTop
      (𝓝 ((omegaCoeff (k + 1)) ^ 2)) :=
    (tendsto_coeff_omegaPS (k + 1)).pow 2
  have h2 : Tendsto (fun N => uInf ^ 2 * (PowerSeries.coeff k (omegaPS N)) ^ 2) atTop
      (𝓝 (uInf ^ 2 * (omegaCoeff k) ^ 2)) :=
    Tendsto.const_mul _ ((tendsto_coeff_omegaPS k).pow 2)
  have h3 : Tendsto (fun N => (PowerSeries.coeff (k + 1) (omegaPS N)) ^ 2
        - uInf ^ 2 * (PowerSeries.coeff k (omegaPS N)) ^ 2) atTop
      (𝓝 ((omegaCoeff (k + 1)) ^ 2 - uInf ^ 2 * (omegaCoeff k) ^ 2)) :=
    h1.sub h2
  have h4 : Tendsto (fun N => PowerSeries.coeff (k + 1) (omegaPS (N + 1))) atTop
      (𝓝 (omegaCoeff (k + 1))) :=
    (tendsto_coeff_omegaPS (k + 1)).comp (tendsto_add_atTop_nat 1)
  have h5 : Tendsto (fun N => (PowerSeries.coeff (k + 1) (omegaPS N)) ^ 2
        - uInf ^ 2 * (PowerSeries.coeff k (omegaPS N)) ^ 2) atTop
      (𝓝 (omegaCoeff (k + 1))) := by
    have hfun : (fun N => (PowerSeries.coeff (k + 1) (omegaPS N)) ^ 2
          - uInf ^ 2 * (PowerSeries.coeff k (omegaPS N)) ^ 2)
        = fun N => PowerSeries.coeff (k + 1) (omegaPS (N + 1)) := by
      funext N
      exact coeff_sq_identity N k
    rw [hfun]
    exact h4
  exact tendsto_nhds_unique h3 h5

end Omega
end Positive
end FormalDerivativeSchanuel
