import FormalDerivativeRiemann.GeneralCubicEuler
import FormalDerivativeRiemann.FunctionFieldZeta
import Mathlib.RingTheory.PowerSeries.Log

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 任意首一三次曲线 ζ 闭式（以 `A_2` 为参数）

对任意首一三次 `f : k[X]`（`k` 奇特征有限域，`q=#k`），令
`χ = chiResC f`、`A_1=AQ χ 1`、`A_2=AQ χ 2`，并令点数序列

`N_r = q^r + 1 + B_r`（`B_r = BQ χ r`；`GeneralCubicEuler` 证明它就是
曲线 `y²=f(x)` 在 `F_{q^r}` 上的仿射点数偏差）。

本文件证明 ζ 函数闭式

`Z(u) = (1 + A_1 u + A_2 u²)/((1-u)(1-q u))`。

与 `GeneralCubicZeta` 不同，这里不需要预先知道 `A_2=q`：只需
`A_0=1`、`A_1=AQ χ 1`、`A_n=0 (n≥3)`（`GeneralCubicResidue`）与双计数
`nA_n=Σ_{j=1}^n B_jA_{n-j}`（`OddCharEuler.double_countingQ`）。由此得到
`B_1=A_1`、`B_2=2A_2−A_1²` 与二阶递推
`B_{n+2}=−A_1B_{n+1}−A_2B_n`，再逐系数验证 `T·L=L'`、`S'=1/(1-u)+q/(1-qu)+L'/L`，
最后用导数唯一性得闭式。
-/

namespace FormalDerivativeRiemann

open Polynomial PowerSeries Finset
open scoped BigOperators

section ZetaGen

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]
variable (f : k[X])

/-- `A_0 = 1`（对任意 `χ`，只要 `χ 1 = 1`）。 -/
theorem AQ_zero_gen {χ : k[X] → ℂ} (hχ1 : χ 1 = 1) : AQ χ 0 = 1 := by
  classical
  rw [AQ]
  have h : monicFinsetQ (k := k) 0 = {1} := by
    ext g
    rw [mem_monicFinsetQ, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hd⟩
      exact monic_eq_one_of_natDegree_zero_k hm hd
    · rintro rfl
      exact ⟨monic_one, natDegree_one⟩
  rw [h, Finset.sum_singleton, hχ1]

/-- `B_1 = A_1`。 -/
theorem BQ_gen_one {χ : k[X] → ℂ} (hχ1 : χ 1 = 1)
    (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q) :
    BQ χ 1 = AQ χ 1 := by
  have h := double_countingQ hχ1 hχmul 1 le_rfl
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, AQ_zero_gen hχ1] at h
  simp only [Nat.cast_one, one_mul, mul_one] at h
  exact h.symm

/-- `B_2 = 2A_2 − A_1²`。 -/
theorem BQ_gen_two {χ : k[X] → ℂ} (hχ1 : χ 1 = 1)
    (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q) :
    BQ χ 2 = 2 * AQ χ 2 - AQ χ 1 ^ 2 := by
  have h := double_countingQ hχ1 hχmul 2 (by norm_num)
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_singleton,
    show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, AQ_zero_gen hχ1] at h
  rw [BQ_gen_one hχ1 hχmul, mul_one] at h
  linear_combination -h

/-- **二阶递推**：`B_{n+2} = −A_1 B_{n+1} − A_2 B_n`。 -/
theorem BQ_gen_recurrence {χ : k[X] → ℂ} (hχ1 : χ 1 = 1)
    (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q)
    (hA : ∀ n : ℕ, 3 ≤ n → AQ χ n = 0) (n : ℕ) (hn : 1 ≤ n) :
    BQ χ (n + 2) = -AQ χ 1 * BQ χ (n + 1) - AQ χ 2 * BQ χ n := by
  have h := double_countingQ hχ1 hχmul (n + 2) (by omega)
  have hsub : ({n, n + 1, n + 2} : Finset ℕ) ⊆ Finset.Icc 1 (n + 2) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    rcases hj with rfl | rfl | rfl <;> omega
  have hzero : ∀ j ∈ Finset.Icc 1 (n + 2), j ∉ ({n, n + 1, n + 2} : Finset ℕ) →
      BQ χ j * AQ χ (n + 2 - j) = 0 := by
    intro j hj hjn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjn
    have hj2 : j ≤ n + 2 := (Finset.mem_Icc.mp hj).2
    have hge : 3 ≤ n + 2 - j := by
      rcases Nat.lt_or_ge j (n + 2) with hlt | hge
      · have h1 : j ≠ n := fun hh => hjn (Or.inl hh)
        have h2 : j ≠ n + 1 := fun hh => hjn (Or.inr (Or.inl hh))
        omega
      · have h3 : j = n + 2 := by omega
        exact absurd h3 (fun hh => hjn (Or.inr (Or.inr hh)))
    rw [hA (n + 2 - j) hge, mul_zero]
  have h3 : (∑ j ∈ ({n, n + 1, n + 2} : Finset ℕ),
        BQ χ j * AQ χ (n + 2 - j))
      = BQ χ n * (AQ χ 2) + BQ χ (n + 1) * (AQ χ 1) + BQ χ (n + 2) := by
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_singleton,
      show n + 2 - n = 2 from by omega, show n + 2 - (n + 1) = 1 from by omega,
      show n + 2 - (n + 2) = 0 from by omega, AQ_zero_gen hχ1, mul_one]
    ring
  rw [← Finset.sum_subset hsub hzero, h3, hA (n + 2) (by omega), mul_zero] at h
  linear_combination -h

/-! ## 系数与幂级数 -/

/-- `L(u) = 1 + A_1 u + A_2 u²`。 -/
noncomputable def LserGen : ℂ⟦X⟧ :=
  1 + PowerSeries.C (AQ (chiResC f) 1) * PowerSeries.X
    + PowerSeries.C (AQ (chiResC f) 2) * PowerSeries.X ^ 2

/-- `T(u) = Σ_n B_{n+1} u^n`。 -/
noncomputable def TserGen : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => BQ (chiResC f) (n + 1)

theorem coeff_C_mul_X_gen' (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C x * (PowerSeries.X : ℂ⟦X⟧))
      = if n = 1 then x else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_ite, mul_one, mul_zero]

theorem coeff_LserGen_zero : PowerSeries.coeff 0 (LserGen f) = 1 := by
  rw [LserGen, map_add, map_add, PowerSeries.coeff_one, coeff_C_mul_X_gen',
    PowerSeries.coeff_C_mul_X_pow]
  norm_num

theorem coeff_LserGen_one : PowerSeries.coeff 1 (LserGen f) = AQ (chiResC f) 1 := by
  rw [LserGen, map_add, map_add, PowerSeries.coeff_one, coeff_C_mul_X_gen',
    PowerSeries.coeff_C_mul_X_pow]
  norm_num

theorem coeff_LserGen_two : PowerSeries.coeff 2 (LserGen f) = AQ (chiResC f) 2 := by
  rw [LserGen, map_add, map_add, PowerSeries.coeff_one, coeff_C_mul_X_gen',
    PowerSeries.coeff_C_mul_X_pow]
  norm_num

theorem coeff_LserGen_ge_three {n : ℕ} (hn : 3 ≤ n) :
    PowerSeries.coeff n (LserGen f) = 0 := by
  rw [LserGen, map_add, map_add, PowerSeries.coeff_one, coeff_C_mul_X_gen',
    PowerSeries.coeff_C_mul_X_pow]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

theorem derivative_LserGen :
    d⁄dX (LserGen f) = PowerSeries.C (AQ (chiResC f) 1)
      + PowerSeries.C (2 * AQ (chiResC f) 2) * PowerSeries.X := by
  rw [LserGen, map_add, map_add, PowerSeries.derivative_one, PowerSeries.derivative_C_mul_X,
    PowerSeries.derivative_C_mul_X_sq]
  ring

/-- **`T·L = L'`**：由 `B_1=A_1`、`B_2=2A_2−A_1²` 与二阶递推逐系数验证。 -/
theorem TserGen_mul_LserGen (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) :
    TserGen f * LserGen f = d⁄dX (LserGen f) := by
  have hχ1 : chiResC f 1 = 1 := chiResC_one f
  have hχmul : ∀ P Q : k[X], chiResC f (P * Q) = chiResC f P * chiResC f Q :=
    fun P Q => chiResC_mul f P Q (by rw [hdeg]; norm_num)
  have hA3 : ∀ n : ℕ, 3 ≤ n → AQ (chiResC f) n = 0 := by
    intro n hn
    exact AQ_eq_zero_of_cubic hf hdeg hk n hn
  have hdecomp : TserGen f * LserGen f
      = TserGen f + PowerSeries.C (AQ (chiResC f) 1) * (TserGen f * PowerSeries.X)
        + PowerSeries.C (AQ (chiResC f) 2) * (TserGen f * PowerSeries.X ^ 2) := by
    rw [LserGen]
    ring
  have hderiv := derivative_LserGen f
  have hmulX : ∀ (q : ℂ⟦X⟧) (d : ℕ),
      PowerSeries.coeff d (q * (PowerSeries.X : ℂ⟦X⟧))
        = if 1 ≤ d then PowerSeries.coeff (d - 1) q else 0 := by
    intro q d
    simpa using PowerSeries.coeff_mul_X_pow' q 1 d
  have hmulX2 : ∀ (q : ℂ⟦X⟧) (d : ℕ),
      PowerSeries.coeff d (q * (PowerSeries.X : ℂ⟦X⟧) ^ 2)
        = if 2 ≤ d then PowerSeries.coeff (d - 2) q else 0 := by
    intro q d
    simpa using PowerSeries.coeff_mul_X_pow' q 2 d
  ext n
  rw [hdecomp, hderiv, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    hmulX, hmulX2, map_add, PowerSeries.coeff_C, coeff_C_mul_X_gen']
  simp only [TserGen, PowerSeries.coeff_mk]
  rcases n with _ | _ | m
  · have h1 : BQ (chiResC f) 1 = AQ (chiResC f) 1 := BQ_gen_one hχ1 hχmul
    norm_num [h1]
  · have h1 : BQ (chiResC f) 1 = AQ (chiResC f) 1 := BQ_gen_one hχ1 hχmul
    have h2 : BQ (chiResC f) 2 = 2 * AQ (chiResC f) 2 - AQ (chiResC f) 1 ^ 2 :=
      BQ_gen_two hχ1 hχmul
    norm_num [h1, h2]
    ring
  · have hle1 : 1 ≤ m + 2 := by omega
    have hle2 : 2 ≤ m + 2 := by omega
    have hne0 : ¬ (m + 2 = 0) := by omega
    have hne1 : ¬ (m + 2 = 1) := by omega
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - 2 = m := by omega
    have h3 : m + 1 + 1 = m + 2 := by omega
    have h4 : m + 2 + 1 = m + 3 := by omega
    simp only [hle1, hle2, if_true, hne0, hne1, if_false, hsub1, hsub2, h3, h4,
      add_zero]
    have hrec := BQ_gen_recurrence hχ1 hχmul hA3 (m + 1) (by omega)
    linear_combination hrec

/-! ## ζ 函数 -/

/-- 复值点数序列 `N_r = q^r + 1 + B_r`（`r=0` 约定为 `1`）。 -/
noncomputable def NcGen (r : ℕ) : ℂ :=
  if r = 0 then 1 else (Fintype.card k : ℂ) ^ r + 1 + BQ (chiResC f) r

/-- 点数级数 `S(u) = Σ_{r≥1} N_r u^r/r`。 -/
noncomputable def SserGen : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else NcGen f n / (n : ℂ)

/-- 对数导数闭式：`S' = 1/(1-u) + q/(1-qu) + L'/L`。 -/
noncomputable def SprimeGen : ℂ⟦X⟧ :=
  Gs 1 + PowerSeries.C (Fintype.card k : ℂ) * Gs (Fintype.card k : ℂ)
    + (d⁄dX (LserGen f)) * (LserGen f)⁻¹

theorem constantCoeff_LserGen : PowerSeries.constantCoeff (LserGen f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_LserGen_zero]

theorem LserGen_inv_mul : (LserGen f)⁻¹ * LserGen f = 1 :=
  PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_LserGen]; norm_num)

theorem TserGen_eq_deriv_mul_inv (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) :
    TserGen f = (d⁄dX (LserGen f)) * (LserGen f)⁻¹ := by
  have hTL := TserGen_mul_LserGen f hf hdeg hk
  calc TserGen f
      = (LserGen f)⁻¹ * (LserGen f * TserGen f) := by
          rw [← mul_assoc, LserGen_inv_mul, one_mul]
    _ = (LserGen f)⁻¹ * (d⁄dX (LserGen f)) := by
          rw [mul_comm (LserGen f) (TserGen f), hTL]
    _ = (d⁄dX (LserGen f)) * (LserGen f)⁻¹ := by rw [mul_comm]

theorem coeff_SprimeGen (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) (n : ℕ) :
    PowerSeries.coeff n (SprimeGen f) = NcGen f (n + 1) := by
  have hcoeff : PowerSeries.coeff n (SprimeGen f)
      = 1 + (Fintype.card k : ℂ) * (Fintype.card k : ℂ) ^ n
        + BQ (chiResC f) (n + 1) := by
    rw [SprimeGen, map_add, map_add, PowerSeries.coeff_C_mul, coeff_Gs, coeff_Gs,
      ← TserGen_eq_deriv_mul_inv f hf hdeg hk, TserGen, PowerSeries.coeff_mk]
    ring
  rw [hcoeff]
  simp only [NcGen, if_neg (Nat.succ_ne_zero n)]
  push_cast
  ring

theorem constantCoeff_SserGen : PowerSeries.constantCoeff (SserGen f) = 0 := by
  simp [SserGen]

theorem hasSubst_SserGen : HasSubst (SserGen f) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_SserGen f)

theorem derivative_SserGen (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) :
    d⁄dX (SserGen f) = SprimeGen f := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_SprimeGen f hf hdeg hk]
  simp only [SserGen, PowerSeries.coeff_mk]
  rw [if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

/-- 由点数定义的 ζ 函数。 -/
noncomputable def ZserGen : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (SserGen f)

theorem constantCoeff_ZserGen : PowerSeries.constantCoeff (ZserGen f) = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (a := SserGen f) (constantCoeff_SserGen f) (PowerSeries.exp ℂ)
  rw [ZserGen]
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (SserGen f) (PowerSeries.exp ℂ)) = 1
  simpa using h

theorem derivative_ZserGen (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) :
    d⁄dX (ZserGen f) = SprimeGen f * ZserGen f := by
  rw [ZserGen, PowerSeries.derivative_subst (hasSubst_SserGen f),
    PowerSeries.derivative_exp, derivative_SserGen f hf hdeg hk, mul_comm]

/-- 有理函数一侧：`L · (1-u)^{-1} · (1-qu)^{-1}`。 -/
noncomputable def ZratGen : ℂ⟦X⟧ :=
  LserGen f * Gs 1 * Gs (Fintype.card k : ℂ)

theorem constantCoeff_ZratGen : PowerSeries.constantCoeff (ZratGen f) = 1 := by
  simp [ZratGen, constantCoeff_LserGen]

theorem derivative_ZratGen (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) :
    d⁄dX (ZratGen f) = SprimeGen f * ZratGen f := by
  set L : ℂ⟦X⟧ := LserGen f with hLdef
  set G1 : ℂ⟦X⟧ := Gs 1 with hG1def
  set Gq : ℂ⟦X⟧ := Gs (Fintype.card k : ℂ) with hGqdef
  have hL0 : PowerSeries.constantCoeff L ≠ 0 := by
    rw [hLdef, constantCoeff_LserGen]
    norm_num
  have hmul : ∀ a b : ℂ⟦X⟧, d⁄dX (a * b) = a * d⁄dX b + b * d⁄dX a := by
    intro a b
    simpa [smul_eq_mul] using Derivation.leibniz (D := d⁄dX) a b
  have hL' : d⁄dX L = PowerSeries.C (AQ (chiResC f) 1)
      + PowerSeries.C (2 * AQ (chiResC f) 2) * PowerSeries.X := by
    rw [hLdef]
    exact derivative_LserGen f
  have hG1' : d⁄dX G1 = PowerSeries.C (1 : ℂ) * G1 ^ 2 := by
    rw [hG1def]
    exact derivative_Gs 1
  have hGq' : d⁄dX Gq = PowerSeries.C (Fintype.card k : ℂ) * Gq ^ 2 := by
    rw [hGqdef]
    exact derivative_Gs _
  have hZ : ZratGen f = L * G1 * Gq := by
    rw [ZratGen, ← hLdef, ← hG1def, ← hGqdef]
  have hdZ : d⁄dX (L * G1 * Gq)
      = (d⁄dX L) * G1 * Gq + L * (PowerSeries.C (1 : ℂ) * G1 ^ 2) * Gq
        + L * G1 * (PowerSeries.C (Fintype.card k : ℂ) * Gq ^ 2) := by
    simp only [hmul, hG1', hGq']
    ring
  have hS : SprimeGen f * (L * G1 * Gq)
      = G1 * (L * G1 * Gq)
        + (PowerSeries.C (Fintype.card k : ℂ) * Gq) * (L * G1 * Gq)
        + ((d⁄dX L) * L⁻¹) * (L * G1 * Gq) := by
    rw [SprimeGen, ← hLdef, ← hG1def, ← hGqdef]
    ring
  have hterm : ((d⁄dX L) * L⁻¹) * (L * G1 * Gq) = (d⁄dX L) * G1 * Gq := by
    calc ((d⁄dX L) * L⁻¹) * (L * G1 * Gq)
        = (d⁄dX L) * (L⁻¹ * L) * (G1 * Gq) := by ring
      _ = (d⁄dX L) * 1 * (G1 * Gq) := by rw [PowerSeries.inv_mul_cancel L hL0]
      _ = (d⁄dX L) * G1 * Gq := by ring
  rw [hZ, hdZ, hS, hterm]
  simp only [map_one, one_mul]
  ring

/-- **ζ 函数闭式**（以 `A_2` 为参数）：`Z(u) = L(u)/((1-u)(1-qu))`。 -/
theorem ZserGen_eq_ratio (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) :
    ZserGen f = LserGen f * Gs 1 * Gs (Fintype.card k : ℂ) := by
  have h : ZserGen f = ZratGen f :=
    eq_of_derivative_eq_mul (derivative_ZserGen f hf hdeg hk)
      (derivative_ZratGen f hf hdeg hk)
      (by rw [constantCoeff_ZserGen, constantCoeff_ZratGen])
  rwa [ZratGen] at h

/-- 消去分母：`Z(u)·(1−u)(1−qu) = L(u)`。 -/
theorem ZserGen_mul_denom (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hk : ringChar k ≠ 2) :
    ZserGen f
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LserGen f := by
  rw [ZserGen_eq_ratio f hf hdeg hk]
  have h1 : Gs (1 : ℂ) * (1 - PowerSeries.X) = 1 := by
    simpa using Gs_mul_one_sub (1 : ℂ)
  have hq : Gs (Fintype.card k : ℂ)
      * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X) = 1 :=
    Gs_mul_one_sub _
  calc LserGen f * Gs 1 * Gs (Fintype.card k : ℂ)
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LserGen f * (Gs 1 * (1 - PowerSeries.X))
          * (Gs (Fintype.card k : ℂ)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X)) := by ring
    _ = LserGen f := by rw [h1, hq]; ring

end ZetaGen

end FormalDerivativeRiemann
