import FormalDerivativeRiemann.FunctionFieldZetaPointCount
import Mathlib.RingTheory.PowerSeries.Log

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 函数域 ζ 函数：由扩域点数定义的 `Z_C`

对有限域 `k`（`#k = q`，奇特征），把曲线 `C : y² = x(x−1)(x−2)` 的射影点数记为
`N_r = #C(F_{q^r})`（`Nproj`，见 `FunctionFieldZetaPointCount`）。本文件定义

`Z_C(u) = exp (Σ_{r≥1} N_r u^r / r)`

为复幂级数 `ZCser`（`PowerSeries.exp` 代入点数级数），并证明

`Z_C(u) = L_Q(u) / ((1 − u)(1 − q u))`，

其中 `L_Q(u) = 1 + S_q u + q u²`。证明方式是导数唯一性：两边常数项都是 `1`，
且都满足线性微分方程 `f' = S' · f`，其中

`S'(u) = Σ_{r≥0} N_{r+1} u^r = 1/(1-u) + q/(1-qu) − ρ/(1-ρu) − ρ̄/(1-ρ̄u)`。

由 `N_{r+1} = q^{r+1} + 1 − (ρ^{r+1} + ρ̄^{r+1})`（`Nproj_eq_rhoC`）逐系数读出 `S'`
的分解；乘积 `L_Q · (1-u)^{-1} · (1-qu)^{-1}` 的导数正是 `S'` 乘自身，故由唯一性
`Z_C` 等于该有理函数的幂级数展开。

主定理：

* `ZCser_eq_ratio`：`ZCser = L_Q · (1-u)^{-1} · (1-qu)^{-1}`（幂级数形式）；
* `ZCser_mul_denom`：`ZCser · (1−u)(1−qu) = L_Q`；
* `ZC_numerator_roots`：分子零点满足 `‖u‖² = q⁻¹`，即 `u = q^{-s}` 时 `Re s = 1/2`。
-/

namespace FormalDerivativeRiemann

open PowerSeries
open scoped BigOperators

/-! ## 几何级数 `(1 − c u)^{-1}` -/

section Geometric

/-- 几何级数 `Σ c^n u^n = (1 − c u)^{-1}`。 -/
noncomputable def Gs (c : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.rescale c (PowerSeries.mk 1)

@[simp]
theorem coeff_Gs (c : ℂ) (n : ℕ) : PowerSeries.coeff n (Gs c) = c ^ n := by
  simp [Gs]

theorem rescale_X (c : ℂ) :
    PowerSeries.rescale c (PowerSeries.X : ℂ⟦X⟧)
      = PowerSeries.C c * PowerSeries.X := by
  ext n
  simp [PowerSeries.coeff_X, mul_comm]

theorem rescale_one_sub (c : ℂ) :
    PowerSeries.rescale c (1 - PowerSeries.X : ℂ⟦X⟧)
      = 1 - PowerSeries.C c * PowerSeries.X := by
  rw [map_sub, map_one, rescale_X]

/-- `Gs c · (1 − c u) = 1`。 -/
theorem Gs_mul_one_sub (c : ℂ) :
    Gs c * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  have h : PowerSeries.rescale c (PowerSeries.mk 1 : ℂ⟦X⟧)
      * PowerSeries.rescale c (1 - PowerSeries.X : ℂ⟦X⟧) = 1 := by
    rw [← map_mul, PowerSeries.mk_one_mul_one_sub_eq_one, map_one]
  simpa [Gs, rescale_one_sub] using h

/-- `(1 − c u)` 的导数是 `−c`。 -/
theorem derivative_one_sub_C_mul_X (c : ℂ) :
    d⁄dX (1 - PowerSeries.C c * PowerSeries.X : ℂ⟦X⟧) = -PowerSeries.C c := by
  simp

/-- 几何级数的导数：`d/du (1 − c u)^{-1} = c (1 − c u)^{-2}`。 -/
theorem derivative_Gs (c : ℂ) :
    d⁄dX (Gs c) = PowerSeries.C c * Gs c ^ 2 := by
  have h := Derivation.leibniz_of_mul_eq_one (D := d⁄dX)
    (a := Gs c) (b := 1 - PowerSeries.C c * PowerSeries.X) (Gs_mul_one_sub c)
  rw [h, derivative_one_sub_C_mul_X, smul_eq_mul]
  ring

end Geometric

/-! ## 点数级数与它的导数 -/

section ZetaSeries

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- 曲线在 `F_{q^r}` 上的射影点数的生成级数
`S(u) = Σ_{r≥1} N_r u^r / r`（形式幂级数，不涉及收敛）。 -/
noncomputable def Sser : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (Nproj (k := k) p n : ℂ) / (n : ℂ)

@[simp]
theorem constantCoeff_Sser : PowerSeries.constantCoeff (Sser (k := k) p) = 0 := by
  simp [Sser]

theorem hasSubst_Sser : HasSubst (Sser (k := k) p) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_Sser (k := k) p)

/-- `S'(u) = Σ_{r≥0} N_{r+1} u^r` 的闭式。 -/
noncomputable def Sprime : ℂ⟦X⟧ :=
  Gs 1 + PowerSeries.C (Fintype.card k : ℂ) * Gs (Fintype.card k : ℂ)
    - PowerSeries.C (rhoC k) * Gs (rhoC k)
    - PowerSeries.C (rho2C k) * Gs (rho2C k)

/-- `S'` 的系数正是下一个点数。 -/
theorem coeff_Sprime (h2 : ringChar k ≠ 2) (n : ℕ) :
    PowerSeries.coeff n (Sprime (k := k)) = (Nproj (k := k) p (n + 1) : ℂ) := by
  have h := Nproj_eq_rhoC (k := k) p (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) h2
  rw [show PowerSeries.coeff n (Sprime (k := k))
      = 1 + (Fintype.card k : ℂ) * (Fintype.card k : ℂ) ^ n
        - rhoC k * (rhoC k) ^ n - rho2C k * (rho2C k) ^ n from by
    simp only [Sprime, map_add, map_sub, coeff_C_mul, coeff_Gs, map_one, one_mul, one_pow]]
  rw [h]
  simp only [pow_succ]
  ring

/-- 点数级数的导数等于 `S'`。 -/
theorem derivative_Sser (h2 : ringChar k ≠ 2) :
    d⁄dX (Sser (k := k) p) = Sprime (k := k) := by
  ext n
  rw [coeff_derivative, coeff_Sprime (k := k) p h2]
  simp only [Sser, coeff_mk]
  rw [if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

/-- **由点数定义的 ζ 函数**：`Z_C(u) = exp(Σ_{r≥1} N_r u^r/r)`。 -/
noncomputable def ZCser : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (Sser (k := k) p)

theorem constantCoeff_ZCser : PowerSeries.constantCoeff (ZCser (k := k) p) = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (a := Sser (k := k) p) (constantCoeff_Sser (k := k) p) (PowerSeries.exp ℂ)
  rw [ZCser]
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (Sser (k := k) p) (PowerSeries.exp ℂ)) = 1
  simpa using h

end ZetaSeries

/-! ## 有理函数一侧：`L_Q · (1−u)^{-1} · (1−qu)^{-1}` -/

section RationalSide

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- `L_Q(u) = 1 + S_q u + q u²`，作为幂级数。 -/
noncomputable def LQser : ℂ⟦X⟧ :=
  1 + PowerSeries.C (Sq k : ℂ) * PowerSeries.X
    + PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X ^ 2

/-- 二次分解：`L_Q(u) = (1 − ρu)(1 − ρ̄u)`。 -/
theorem LQser_factor (h2 : ringChar k ≠ 2) :
    LQser (k := k) =
      (1 - PowerSeries.C (rhoC k) * PowerSeries.X)
        * (1 - PowerSeries.C (rho2C k) * PowerSeries.X) := by
  have key : (1 - PowerSeries.C (rhoC k) * PowerSeries.X)
        * (1 - PowerSeries.C (rho2C k) * PowerSeries.X)
      = 1 - (PowerSeries.C (rhoC k) + PowerSeries.C (rho2C k)) * PowerSeries.X
        + (PowerSeries.C (rhoC k) * PowerSeries.C (rho2C k)) * PowerSeries.X ^ 2 := by
    ring
  rw [key, ← map_add, ← map_mul, rhoC_add_rho2C, rhoC_mul_rho2C (k := k) h2]
  simp only [LQser, map_neg]
  ring

/-- 有理函数一侧的幂级数：`L_Q · (1−u)^{-1} · (1−qu)^{-1}`。 -/
noncomputable def Zrat : ℂ⟦X⟧ :=
  (1 - PowerSeries.C (rhoC k) * PowerSeries.X)
    * (1 - PowerSeries.C (rho2C k) * PowerSeries.X)
    * Gs 1 * Gs (Fintype.card k : ℂ)

theorem Zrat_eq_LQ_mul (h2 : ringChar k ≠ 2) :
    Zrat (k := k) = LQser (k := k) * Gs 1 * Gs (Fintype.card k : ℂ) := by
  rw [Zrat, LQser_factor (k := k) h2]

@[simp]
theorem constantCoeff_Gs (c : ℂ) : PowerSeries.constantCoeff (Gs c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Gs, PowerSeries.coeff_rescale,
    PowerSeries.coeff_mk]
  simp

theorem constantCoeff_Zrat : PowerSeries.constantCoeff (Zrat (k := k)) = 1 := by
  simp [Zrat]

/-- `Zrat` 满足与 `ZCser` 相同的线性微分方程 `f' = S' · f`。 -/
theorem derivative_Zrat (h2 : ringChar k ≠ 2) :
    d⁄dX (Zrat (k := k)) = Sprime (k := k) * Zrat (k := k) := by
  set A : ℂ⟦X⟧ := 1 - PowerSeries.C (rhoC k) * PowerSeries.X with hA
  set B : ℂ⟦X⟧ := 1 - PowerSeries.C (rho2C k) * PowerSeries.X with hB
  set G1 : ℂ⟦X⟧ := Gs 1 with hG1
  set Gq : ℂ⟦X⟧ := Gs (Fintype.card k : ℂ) with hGq
  set Gρ : ℂ⟦X⟧ := Gs (rhoC k) with hGρ
  set Gρ2 : ℂ⟦X⟧ := Gs (rho2C k) with hGρ2
  have hZ : Zrat (k := k) = A * B * G1 * Gq := by
    rw [Zrat, ← hA, ← hB, ← hG1, ← hGq]
  have hmul : ∀ f g : ℂ⟦X⟧, d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
    intro f g
    simpa [smul_eq_mul] using Derivation.leibniz (D := d⁄dX) f g
  have hA' : d⁄dX A = -(PowerSeries.C (rhoC k) : ℂ⟦X⟧) := by
    rw [hA]
    exact derivative_one_sub_C_mul_X (rhoC k)
  have hB' : d⁄dX B = -(PowerSeries.C (rho2C k) : ℂ⟦X⟧) := by
    rw [hB]
    exact derivative_one_sub_C_mul_X (rho2C k)
  have hG1' : d⁄dX G1 = PowerSeries.C (1 : ℂ) * G1 ^ 2 := by
    rw [hG1]
    exact derivative_Gs 1
  have hGq' : d⁄dX Gq = PowerSeries.C (Fintype.card k : ℂ) * Gq ^ 2 := by
    rw [hGq]
    exact derivative_Gs (Fintype.card k : ℂ)
  have hGρA : Gρ * A = 1 := by
    rw [hGρ, hA]
    exact Gs_mul_one_sub (rhoC k)
  have hGρ2B : Gρ2 * B = 1 := by
    rw [hGρ2, hB]
    exact Gs_mul_one_sub (rho2C k)
  have hdZ : d⁄dX (A * B * G1 * Gq)
      = -(PowerSeries.C (rhoC k)) * B * G1 * Gq
        + A * (-(PowerSeries.C (rho2C k))) * G1 * Gq
        + A * B * G1 ^ 2 * Gq
        + A * B * G1 * (PowerSeries.C (Fintype.card k : ℂ) * Gq ^ 2) := by
    simp only [hmul, hA', hB', hG1', hGq']
    simp only [map_one, one_mul]
    ring
  have hZρ : Gρ * (A * B * G1 * Gq) = B * G1 * Gq := by
    calc Gρ * (A * B * G1 * Gq) = (Gρ * A) * (B * G1 * Gq) := by ring
      _ = 1 * (B * G1 * Gq) := by rw [hGρA]
      _ = B * G1 * Gq := one_mul _
  have hZρ2 : Gρ2 * (A * B * G1 * Gq) = A * G1 * Gq := by
    calc Gρ2 * (A * B * G1 * Gq) = (Gρ2 * B) * (A * G1 * Gq) := by ring
      _ = 1 * (A * G1 * Gq) := by rw [hGρ2B]
      _ = A * G1 * Gq := one_mul _
  have hS : Sprime (k := k) * (A * B * G1 * Gq)
      = G1 * (A * B * G1 * Gq) + (PowerSeries.C (Fintype.card k : ℂ) * Gq)
          * (A * B * G1 * Gq)
        - (PowerSeries.C (rhoC k) * Gρ) * (A * B * G1 * Gq)
        - (PowerSeries.C (rho2C k) * Gρ2) * (A * B * G1 * Gq) := by
    simp only [Sprime, add_mul, sub_mul]
    rw [← hG1, ← hGq, ← hGρ, ← hGρ2]
  rw [hZ, hdZ, hS]
  rw [show (PowerSeries.C (rhoC k) * Gρ) * (A * B * G1 * Gq)
      = PowerSeries.C (rhoC k) * (Gρ * (A * B * G1 * Gq)) from by ring,
    show (PowerSeries.C (rho2C k) * Gρ2) * (A * B * G1 * Gq)
      = PowerSeries.C (rho2C k) * (Gρ2 * (A * B * G1 * Gq)) from by ring,
    hZρ, hZρ2]
  ring

end RationalSide

/-! ## 导数唯一性 -/

section Uniqueness

/-- 若 `f' = g · f`、`h' = g · h` 且常数项相同，则 `f = h`（系数递推）。 -/
theorem eq_of_derivative_eq_mul {g f h : ℂ⟦X⟧}
    (hf : d⁄dX f = g * f) (hh : d⁄dX h = g * h)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff h) : f = h := by
  have hderiv : d⁄dX (f - h) = g * (f - h) := by
    rw [map_sub, hf, hh, mul_sub]
  have hc : PowerSeries.constantCoeff (f - h) = 0 := by
    rw [map_sub, h0, sub_self]
  have hw : ∀ n, PowerSeries.coeff n (f - h) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
      | m + 1 =>
        have hcoeff := congrArg (PowerSeries.coeff m) hderiv
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hcoeff
        have hsum : (∑ q ∈ Finset.antidiagonal m,
            PowerSeries.coeff q.1 g * PowerSeries.coeff q.2 (f - h)) = 0 := by
          apply Finset.sum_eq_zero
          rintro ⟨i, j⟩ hij
          rw [Finset.mem_antidiagonal] at hij
          have hj : j < m + 1 := by omega
          rw [ih j hj, mul_zero]
        rw [hsum] at hcoeff
        have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        exact (mul_eq_zero.mp hcoeff).resolve_right hm
  exact sub_eq_zero.mp (PowerSeries.ext hw)

end Uniqueness

/-! ## 主定理：`Z_C` 等于有理函数 -/

section Main

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- `ZCser` 满足 `f' = S' · f`。 -/
theorem derivative_ZCser (h2 : ringChar k ≠ 2) :
    d⁄dX (ZCser (k := k) p) = Sprime (k := k) * ZCser (k := k) p := by
  rw [ZCser, PowerSeries.derivative_subst (hasSubst_Sser (k := k) p),
    PowerSeries.derivative_exp, derivative_Sser (k := k) p h2, mul_comm]

/-- **函数域 ζ 函数的闭式**（幂级数形式）：
`Z_C(u) = L_Q(u) · (1−u)^{-1} · (1−qu)^{-1}`。 -/
theorem ZCser_eq_ratio (h2 : ringChar k ≠ 2) :
    ZCser (k := k) p = LQser (k := k) * Gs 1 * Gs (Fintype.card k : ℂ) := by
  rw [← Zrat_eq_LQ_mul (k := k) h2]
  exact eq_of_derivative_eq_mul (derivative_ZCser (k := k) p h2)
    (derivative_Zrat (k := k) h2)
    (by rw [constantCoeff_ZCser, constantCoeff_Zrat])

/-- 消去分母的形式：`Z_C(u) · (1−u)(1−qu) = L_Q(u)`。 -/
theorem ZCser_mul_denom (h2 : ringChar k ≠ 2) :
    ZCser (k := k) p
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LQser (k := k) := by
  rw [ZCser_eq_ratio (k := k) p h2]
  have h1 : Gs (1 : ℂ) * (1 - PowerSeries.X) = 1 := by
    simpa using Gs_mul_one_sub (1 : ℂ)
  have hq : Gs (Fintype.card k : ℂ)
      * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X) = 1 :=
    Gs_mul_one_sub _
  calc LQser (k := k) * Gs 1 * Gs (Fintype.card k : ℂ)
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LQser (k := k) * (Gs 1 * (1 - PowerSeries.X))
          * (Gs (Fintype.card k : ℂ)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X)) := by ring
    _ = LQser (k := k) := by rw [h1, hq]; ring

/-- `(1 − c u)^{-1} = Gs c`。 -/
theorem inv_one_sub_C_mul_X (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X : ℂ⟦X⟧)⁻¹ = Gs c := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  exact Gs_mul_one_sub c

/-- `(1 − u)^{-1} = Gs 1`。 -/
theorem inv_one_sub_X : (1 - PowerSeries.X : ℂ⟦X⟧)⁻¹ = Gs 1 := by
  simpa using inv_one_sub_C_mul_X 1

/-- **`Z_C` 的有理函数形式**：`Z_C(u) = L_Q(u)/((1−u)(1−qu))`。 -/
theorem ZCser_eq_div (h2 : ringChar k ≠ 2) :
    ZCser (k := k) p
      = LQser (k := k) * (1 - PowerSeries.X)⁻¹
        * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X)⁻¹ := by
  rw [ZCser_eq_ratio (k := k) p h2, ← inv_one_sub_X, ← inv_one_sub_C_mul_X]

/-- **函数域 RH 出口（ζ 形式）**：`Z_C` 的分子是 `L_Q`，其零点满足
`‖u‖² = q⁻¹`；写 `u = q^{-s}` 即 `Re s = 1/2`。 -/
theorem ZC_numerator_roots (h2 : ringChar k ≠ 2) :
    (∀ u : ℂ, LQ k u = 0 → ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹) ∧
    (∀ s : ℂ, LQ k ((Fintype.card k : ℂ) ^ (-s)) = 0 → s.re = 1 / 2) :=
  ⟨fun _ hu => LQ_root_normSq (k := k) h2 hu,
    fun _ h => LQ_critical_line (k := k) h2 h⟩

end Main

end FormalDerivativeRiemann
