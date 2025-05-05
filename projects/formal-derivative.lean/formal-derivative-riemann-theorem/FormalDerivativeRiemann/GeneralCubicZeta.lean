import FormalDerivativeRiemann.GeneralCubicNorm
import FormalDerivativeRiemann.FunctionFieldZeta
import Mathlib.RingTheory.PowerSeries.Log

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 一般分裂三次曲线的 ζ 函数闭式

对任意奇特征有限域 `k`（`q=#k`）与互异 `a,b,c ∈ k`，考虑曲线

`E : y² = (x-a)(x-b)(x-c)`

的射影点数 `N_r = N_aff(F_{q^r}) + 1`，并定义

`Z_E(u) = exp(Σ_{r≥1} N_r u^r / r)`。

本文件证明**不借助显式特征根**的闭式

`Z_E(u) = L(u) / ((1-u)(1-q u))`，`L(u) = 1 + S_f u + q u²`，

其中 `S_f = Σ_{x∈k} η((x-a)(x-b)(x-c))`。

证明路线与指定曲线 `FunctionFieldZeta` 相同（导数唯一性），区别是用
Euler 系数 `B_j`（`GeneralCubicNorm.Naff_fabc_sub_card_eq_BQ`）代替显式根
`ρ,ρ̄`：`Σ_j B_j u^j = u L'/L` 由二阶递推 `B_{j+2} = -S_f B_{j+1} - q B_j`
直接得到，故对数导数 `S'(u) = Σ_{j≥0} N_{j+1} u^j` 有闭式

`S' = 1/(1-u) + q/(1-q u) + L'/L`。
-/

namespace FormalDerivativeRiemann

open PowerSeries Finset
open scoped BigOperators

section PointCount

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 仿射曲线 `y²=(x-a)(x-b)(x-c)` 在 `K` 上的点数。 -/
noncomputable def NaffG (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (a b c : K) : ℕ :=
  (Finset.univ.filter (fun p : K × K =>
    p.2 ^ 2 = (p.1 - a) * (p.1 - b) * (p.1 - c))).card

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- 曲线在 `F_{q^r}` 上的射影点数（仿射点数加唯一无穷远点）。
`r = 0` 的值不参与 ζ 级数，约定为 `1`。 -/
noncomputable def Ngen (a b c : k) (r : ℕ) : ℕ :=
  if h : r = 0 then 1 else
    haveI : NeZero r := ⟨h⟩
    letI : Fintype (FiniteField.Extension k p r) := Fintype.ofFinite _
    letI : DecidableEq (FiniteField.Extension k p r) := Classical.decEq _
    NaffG (FiniteField.Extension k p r)
      (algebraMap k (FiniteField.Extension k p r) a)
      (algebraMap k (FiniteField.Extension k p r) b)
      (algebraMap k (FiniteField.Extension k p r) c) + 1

/-- 点数闭式：`N_r = q^r + 1 + B_r`。 -/
theorem Ngen_eq (a b c : k) (r : ℕ) (hr : 1 ≤ r) (hk : ringChar k ≠ 2) :
    (Ngen (p := p) a b c r : ℂ)
      = (Fintype.card k : ℂ) ^ r + 1 + BQ (chiQCabc a b c) r := by
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  haveI : NeZero r := ⟨hr0⟩
  letI : Fintype (FiniteField.Extension k p r) := Fintype.ofFinite _
  letI : DecidableEq (FiniteField.Extension k p r) := Classical.decEq _
  have hcard : Fintype.card (FiniteField.Extension k p r) = Fintype.card k ^ r := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have h := Naff_fabc_sub_card_eq_BQ (K := FiniteField.Extension k p r) a b c r hr hk hcard
  have hnaff : ((NaffG (FiniteField.Extension k p r)
        (algebraMap k (FiniteField.Extension k p r) a)
        (algebraMap k (FiniteField.Extension k p r) b)
        (algebraMap k (FiniteField.Extension k p r) c) : ℕ) : ℂ)
      = (Fintype.card (FiniteField.Extension k p r) : ℂ) + BQ (chiQCabc a b c) r := by
    have h' := h
    push_cast at h'
    unfold NaffG
    linear_combination h'
  simp only [Ngen, dif_neg hr0, Nat.cast_add, Nat.cast_one]
  rw [hnaff, hcard]
  push_cast
  ring

end PointCount

/-! ## 有理函数一侧的系数 -/

section Series

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- `L(u) = 1 + S_f u + q u²`，作为幂级数。 -/
noncomputable def LserG (a b c : k) : ℂ⟦X⟧ :=
  1 + PowerSeries.C (Sf a b c : ℂ) * PowerSeries.X
    + PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X ^ 2

/-- Euler 系数后移一级的级数 `T(u) = Σ_n B_{n+1} u^n`。 -/
noncomputable def TserG (a b c : k) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => (BQ (chiQCabc a b c) (n + 1) : ℂ)

/-- `C x * X` 的系数。 -/
theorem coeff_C_mul_X_gen (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C x * (PowerSeries.X : ℂ⟦X⟧))
      = if n = 1 then x else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_ite, mul_one, mul_zero]

theorem coeff_LserG_zero (a b c : k) : PowerSeries.coeff 0 (LserG a b c) = 1 := by
  rw [LserG, map_add, map_add, PowerSeries.coeff_one, coeff_C_mul_X_gen,
    PowerSeries.coeff_C_mul_X_pow]
  norm_num

theorem coeff_LserG_one (a b c : k) :
    PowerSeries.coeff 1 (LserG a b c) = (Sf a b c : ℂ) := by
  rw [LserG, map_add, map_add, PowerSeries.coeff_one, coeff_C_mul_X_gen,
    PowerSeries.coeff_C_mul_X_pow]
  norm_num

theorem coeff_LserG_two (a b c : k) :
    PowerSeries.coeff 2 (LserG a b c) = (Fintype.card k : ℂ) := by
  rw [LserG, map_add, map_add, PowerSeries.coeff_one, coeff_C_mul_X_gen,
    PowerSeries.coeff_C_mul_X_pow]
  norm_num

theorem coeff_LserG_ge_three (a b c : k) {n : ℕ} (hn : 3 ≤ n) :
    PowerSeries.coeff n (LserG a b c) = 0 := by
  rw [LserG, map_add, map_add, PowerSeries.coeff_one, coeff_C_mul_X_gen,
    PowerSeries.coeff_C_mul_X_pow]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

/-- `L` 的导数。 -/
theorem derivative_LserG (a b c : k) :
    d⁄dX (LserG a b c) = PowerSeries.C (Sf a b c : ℂ)
      + PowerSeries.C ((Fintype.card k : ℂ) * 2) * PowerSeries.X := by
  rw [LserG, map_add, map_add, derivative_one, derivative_C_mul_X, derivative_C_mul_X_sq]
  ring

/-- **`T·L = L'`**：由二阶递推逐系数验证。 -/
theorem TserG_mul_LserG {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    TserG a b c * LserG a b c = d⁄dX (LserG a b c) := by
  have hdecomp : TserG a b c * LserG a b c
      = TserG a b c + PowerSeries.C (Sf a b c : ℂ) * (TserG a b c * PowerSeries.X)
        + PowerSeries.C (Fintype.card k : ℂ) * (TserG a b c * PowerSeries.X ^ 2) := by
    rw [LserG]
    ring
  have hderiv := derivative_LserG a b c
  have hmulX : ∀ (p : ℂ⟦X⟧) (d : ℕ),
      PowerSeries.coeff d (p * (PowerSeries.X : ℂ⟦X⟧))
        = if 1 ≤ d then PowerSeries.coeff (d - 1) p else 0 := by
    intro p d
    simpa using PowerSeries.coeff_mul_X_pow' p 1 d
  have hmulX2 : ∀ (p : ℂ⟦X⟧) (d : ℕ),
      PowerSeries.coeff d (p * (PowerSeries.X : ℂ⟦X⟧) ^ 2)
        = if 2 ≤ d then PowerSeries.coeff (d - 2) p else 0 := by
    intro p d
    simpa using PowerSeries.coeff_mul_X_pow' p 2 d
  ext n
  rw [hdecomp, hderiv, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    hmulX, hmulX2, map_add, PowerSeries.coeff_C, coeff_C_mul_X_gen]
  simp only [TserG, PowerSeries.coeff_mk]
  rcases n with _ | _ | m
  · -- `n = 0`
    have h1 : BQ (chiQCabc a b c) 1 = (Sf a b c : ℂ) := BQabc_one a b c
    norm_num [h1]
  · -- `n = 1`
    have h1 : BQ (chiQCabc a b c) 1 = (Sf a b c : ℂ) := BQabc_one a b c
    have h2 : BQ (chiQCabc a b c) 2
        = 2 * (Fintype.card k : ℂ) - (Sf a b c : ℂ) ^ 2 :=
      BQabc_two hab hac hbc hk
    norm_num [h1, h2]
    ring
  · -- `n = m + 2`
    have hle1 : 1 ≤ m + 2 := by omega
    have hle2 : 2 ≤ m + 2 := by omega
    have hne0 : ¬ (m + 2 = 0) := by omega
    have hne1 : ¬ (m + 2 = 1) := by omega
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - 2 = m := by omega
    have h3 : m + 1 + 1 = m + 2 := by omega
    have h4 : m + 2 + 1 = m + 3 := by omega
    simp only [hle1, hle2, if_true, hne0, hne1, if_false, hsub1, hsub2, h3, h4,
      add_zero]
    have hrec := BQabc_recurrence hab hac hbc hk (m + 1) (by omega)
    linear_combination hrec

end Series

/-! ## ζ 函数：点数级数、微分方程与闭式 -/

section Zeta

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- 对数导数的闭式：`S' = 1/(1-u) + q/(1-qu) + L'/L`。 -/
noncomputable def SprimeG (a b c : k) : ℂ⟦X⟧ :=
  Gs 1 + PowerSeries.C (Fintype.card k : ℂ) * Gs (Fintype.card k : ℂ)
    + (d⁄dX (LserG a b c)) * (LserG a b c)⁻¹

theorem constantCoeff_LserG (a b c : k) :
    PowerSeries.constantCoeff (LserG a b c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_LserG_zero]

theorem LserG_inv_mul (a b c : k) :
    (LserG a b c)⁻¹ * LserG a b c = 1 :=
  PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_LserG]; norm_num)

/-- `T = L'/L`：从 `T·L = L'` 与 `L` 可逆得到。 -/
theorem TserG_eq_deriv_mul_inv {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    TserG a b c = (d⁄dX (LserG a b c)) * (LserG a b c)⁻¹ := by
  have hTL := TserG_mul_LserG hab hac hbc hk
  calc TserG a b c
      = (LserG a b c)⁻¹ * (LserG a b c * TserG a b c) := by
          rw [← mul_assoc, LserG_inv_mul, one_mul]
    _ = (LserG a b c)⁻¹ * (d⁄dX (LserG a b c)) := by
          rw [mul_comm (LserG a b c) (TserG a b c), hTL]
    _ = (d⁄dX (LserG a b c)) * (LserG a b c)⁻¹ := by rw [mul_comm]

/-- `S'` 的系数就是下一个点数。 -/
theorem coeff_SprimeG {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) (n : ℕ) :
    PowerSeries.coeff n (SprimeG a b c) = (Ngen (p := p) a b c (n + 1) : ℂ) := by
  have hcoeff : PowerSeries.coeff n (SprimeG a b c)
      = 1 + (Fintype.card k : ℂ) * (Fintype.card k : ℂ) ^ n
        + (BQ (chiQCabc a b c) (n + 1) : ℂ) := by
    rw [SprimeG, map_add, map_add, PowerSeries.coeff_C_mul, coeff_Gs, coeff_Gs,
      ← TserG_eq_deriv_mul_inv hab hac hbc hk, TserG, PowerSeries.coeff_mk]
    ring
  rw [hcoeff, Ngen_eq (p := p) a b c (n + 1) (by omega) hk]
  ring

/-- 点数级数 `S(u) = Σ_{r≥1} N_r u^r/r`。 -/
noncomputable def SserG (a b c : k) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (Ngen (p := p) a b c n : ℂ) / (n : ℂ)

@[simp]
theorem constantCoeff_SserG (a b c : k) :
    PowerSeries.constantCoeff (SserG (p := p) a b c) = 0 := by
  simp [SserG]

theorem hasSubst_SserG (a b c : k) : HasSubst (SserG (p := p) a b c) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_SserG (p := p) a b c)

theorem derivative_SserG {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    d⁄dX (SserG (p := p) a b c) = SprimeG a b c := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_SprimeG (p := p) hab hac hbc hk]
  simp only [SserG, PowerSeries.coeff_mk]
  rw [if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

/-- 由点数定义的 ζ 函数。 -/
noncomputable def ZserG (a b c : k) : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (SserG (p := p) a b c)

theorem constantCoeff_ZserG (a b c : k) :
    PowerSeries.constantCoeff (ZserG (p := p) a b c) = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (a := SserG (p := p) a b c) (constantCoeff_SserG (p := p) a b c) (PowerSeries.exp ℂ)
  rw [ZserG]
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (SserG (p := p) a b c) (PowerSeries.exp ℂ)) = 1
  simpa using h

theorem derivative_ZserG {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    d⁄dX (ZserG (p := p) a b c) = SprimeG a b c * ZserG (p := p) a b c := by
  rw [ZserG, PowerSeries.derivative_subst (hasSubst_SserG (p := p) a b c),
    PowerSeries.derivative_exp, derivative_SserG (p := p) hab hac hbc hk, mul_comm]

/-- 有理函数一侧：`L · (1-u)^{-1} · (1-qu)^{-1}`。 -/
noncomputable def ZratG (a b c : k) : ℂ⟦X⟧ :=
  LserG a b c * Gs 1 * Gs (Fintype.card k : ℂ)

theorem constantCoeff_ZratG (a b c : k) : PowerSeries.constantCoeff (ZratG a b c) = 1 := by
  simp [ZratG, constantCoeff_LserG]

theorem derivative_ZratG {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    d⁄dX (ZratG a b c) = SprimeG a b c * ZratG a b c := by
  set L : ℂ⟦X⟧ := LserG a b c with hLdef
  set G1 : ℂ⟦X⟧ := Gs 1 with hG1def
  set Gq : ℂ⟦X⟧ := Gs (Fintype.card k : ℂ) with hGqdef
  have hL0 : PowerSeries.constantCoeff L ≠ 0 := by
    rw [hLdef, constantCoeff_LserG]
    norm_num
  have hmul : ∀ f g : ℂ⟦X⟧, d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
    intro f g
    simpa [smul_eq_mul] using Derivation.leibniz (D := d⁄dX) f g
  have hL' : d⁄dX L = PowerSeries.C (Sf a b c : ℂ)
      + PowerSeries.C ((Fintype.card k : ℂ) * 2) * PowerSeries.X := by
    rw [hLdef]
    exact derivative_LserG a b c
  have hG1' : d⁄dX G1 = PowerSeries.C (1 : ℂ) * G1 ^ 2 := by
    rw [hG1def]
    exact derivative_Gs 1
  have hGq' : d⁄dX Gq = PowerSeries.C (Fintype.card k : ℂ) * Gq ^ 2 := by
    rw [hGqdef]
    exact derivative_Gs _
  have hZ : ZratG a b c = L * G1 * Gq := by
    rw [ZratG, ← hLdef, ← hG1def, ← hGqdef]
  have hdZ : d⁄dX (L * G1 * Gq)
      = (d⁄dX L) * G1 * Gq + L * (PowerSeries.C (1 : ℂ) * G1 ^ 2) * Gq
        + L * G1 * (PowerSeries.C (Fintype.card k : ℂ) * Gq ^ 2) := by
    simp only [hmul, hG1', hGq']
    ring
  have hS : SprimeG a b c * (L * G1 * Gq)
      = G1 * (L * G1 * Gq)
        + (PowerSeries.C (Fintype.card k : ℂ) * Gq) * (L * G1 * Gq)
        + ((d⁄dX L) * L⁻¹) * (L * G1 * Gq) := by
    rw [SprimeG, ← hLdef, ← hG1def, ← hGqdef]
    ring
  have hterm : ((d⁄dX L) * L⁻¹) * (L * G1 * Gq) = (d⁄dX L) * G1 * Gq := by
    calc ((d⁄dX L) * L⁻¹) * (L * G1 * Gq)
        = (d⁄dX L) * (L⁻¹ * L) * (G1 * Gq) := by ring
      _ = (d⁄dX L) * 1 * (G1 * Gq) := by rw [PowerSeries.inv_mul_cancel L hL0]
      _ = (d⁄dX L) * G1 * Gq := by ring
  rw [hZ, hdZ, hS, hterm]
  simp only [map_one, one_mul]
  ring

/-- **ζ 函数闭式**：`Z_E(u) = L(u)/((1-u)(1-qu))`。 -/
theorem ZserG_eq_ratio {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    ZserG (p := p) a b c = LserG a b c * Gs 1 * Gs (Fintype.card k : ℂ) := by
  have h : ZserG (p := p) a b c = ZratG a b c :=
    eq_of_derivative_eq_mul (derivative_ZserG (p := p) hab hac hbc hk)
      (derivative_ZratG hab hac hbc hk)
      (by rw [constantCoeff_ZserG, constantCoeff_ZratG])
  rwa [ZratG] at h

/-- 消去分母：`Z_E(u)·(1−u)(1−qu) = L(u)`。 -/
theorem ZserG_mul_denom {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) :
    ZserG (p := p) a b c
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LserG a b c := by
  rw [ZserG_eq_ratio (p := p) hab hac hbc hk]
  have h1 : Gs (1 : ℂ) * (1 - PowerSeries.X) = 1 := by
    simpa using Gs_mul_one_sub (1 : ℂ)
  have hq : Gs (Fintype.card k : ℂ)
      * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X) = 1 :=
    Gs_mul_one_sub _
  calc LserG a b c * Gs 1 * Gs (Fintype.card k : ℂ)
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LserG a b c * (Gs 1 * (1 - PowerSeries.X))
          * (Gs (Fintype.card k : ℂ)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X)) := by ring
    _ = LserG a b c := by rw [h1, hq]; ring

/-- **分子零点 = L 的零点**：判别式界 `S_f² ≤ 4q` 下，分子 `L(u)=1+S_f u+q u²`
的复零点满足 `‖u‖²=q⁻¹`，写 `u=q^{-s}` 即 `Re s=1/2`。 -/
theorem ZserG_numerator_roots {a b c : k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hk : ringChar k ≠ 2) (hbound : (Sf a b c : ℝ) ^ 2 ≤ 4 * (Fintype.card k : ℝ)) :
    (∀ u : ℂ, LQabc a b c u = 0 → ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹) ∧
      (∀ s : ℂ, LQabc a b c ((Fintype.card k : ℂ) ^ (-s)) = 0 → s.re = 1 / 2) :=
  ⟨fun _ hu => LQabc_root_normSq hab hac hbc hk hbound hu,
    fun _ h => LQabc_critical_line hab hac hbc hk hbound h⟩

end Zeta

end FormalDerivativeRiemann
