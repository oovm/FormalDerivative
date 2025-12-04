import FormalDerivativeRiemann.KummerThreePointRH
import FormalDerivativeRiemann.ZetaClosedForm

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三点覆盖的 zeta 闭式（逻辑块 K2b）

把 K2a 的分子多项式接回**点数定义的 zeta 函数**：

`Z_C(u) = exp(Σ_{r≥1} N_r u^r / r) = LK(u)·(1−u)⁻¹·(1−qu)⁻¹`，

其中 `N_r = q^r + 1 + Σ_{φ≠1} BQ(kummerRes φ D) r` 是逐层点数读数
（G5a/G5c 的 Euler 系数形式），`LK(u) = ∏_{φ≠1}(1 + A_1(φ)u)`。

证明结构与超椭圆版本 (`FunctionFieldZeta`) 相同：乘积的对数导数（无除法）、
每个一次因子的导数 `(1+au)' = a`、系数对账（K1 的 `BQ n = −(−A_1)ⁿ`），
最后由 `eq_of_derivative_eq_mul`（同一 ODE + 相同常数项）得闭式。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## 乘积的对数导数 -/

/-- **乘积的对数导数**（无除法）：若 `f i * g i = 1`，则
`d(∏ f) = (∏ f) · Σ (d f i)·g i`。 -/
theorem derivative_prod_eq_mul_sum {ι : Type*} (s : Finset ι) (f g : ι → ℂ⟦X⟧)
    (h : ∀ i ∈ s, f i * g i = 1) :
    d⁄dX (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, (d⁄dX (f i)) * g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    have ha' : f a * g a = 1 := h a (Finset.mem_insert_self a s)
    have ih' : d⁄dX (∏ i ∈ s, f i)
        = (∏ i ∈ s, f i) * ∑ i ∈ s, (d⁄dX (f i)) * g i :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [ih', mul_add]
    have hsplit : f a * (∏ i ∈ s, f i) * ((d⁄dX (f a)) * g a)
        = (d⁄dX (f a)) * ∏ i ∈ s, f i := by
      rw [show f a * (∏ i ∈ s, f i) * ((d⁄dX (f a)) * g a)
          = (f a * g a) * ((d⁄dX (f a)) * ∏ i ∈ s, f i) by ring,
        ha', one_mul]
    rw [hsplit]
    ring

/-- 一次因子的导数：`(1 + a u)' = a`。 -/
theorem derivative_linear (a : ℂ) :
    d⁄dX (1 + PowerSeries.C a * (PowerSeries.X : ℂ⟦X⟧)) = PowerSeries.C a := by
  rw [Derivation.map_add, PowerSeries.derivative_one, PowerSeries.derivative_C_mul_X, zero_add]

/-- 一次因子的对数导数：`(1 + a u)' = (a·Gs(−a))·(1 + a u)`。 -/
theorem derivative_linear_eq_mul (a : ℂ) :
    d⁄dX (1 + PowerSeries.C a * (PowerSeries.X : ℂ⟦X⟧))
      = (PowerSeries.C a * Gs (-a)) * (1 + PowerSeries.C a * PowerSeries.X) := by
  have h : Gs (-a) * (1 + PowerSeries.C a * PowerSeries.X) = 1 := by
    have h0 := Gs_mul_one_sub (-a)
    rw [map_neg] at h0
    rwa [show (1 : ℂ⟦X⟧) - (-PowerSeries.C a) * PowerSeries.X
      = 1 + PowerSeries.C a * PowerSeries.X by ring] at h0
  rw [derivative_linear, mul_assoc, h, mul_one]

/-- `geomOne = Gs 1`。 -/
theorem geomOne_eq_Gs : (geomOne : ℂ⟦X⟧) = Gs 1 := by
  ext n
  rw [geomOne, PowerSeries.coeff_mk, coeff_Gs]
  simp

/-- `geomGeom c = Gs c`。 -/
theorem geomGeom_eq_Gs (c : ℂ) : geomGeom c = Gs c := by
  ext n
  rw [geomGeom, PowerSeries.coeff_mk, coeff_Gs]

/-! ## 定义 -/

/-- 非平凡扭子群（去掉平凡特征的 `Finset`）。 -/
noncomputable def sK : Finset (Xm k m) :=
  (Finset.univ : Finset (Xm k m)).erase (oneXm k m)

/-- 分子一次项系数 `a_φ = A_1(φ)`。 -/
noncomputable def aK (φ : Xm k m) : ℂ :=
  AQ (kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X])) 1

/-- 分子（幂级数形式）：`∏_{φ≠1}(1 + a_φ u)`。 -/
noncomputable def LKser : ℂ⟦X⟧ :=
  ∏ φ ∈ sK (k := k) (m := m), (1 + PowerSeries.C (aK φ) * PowerSeries.X)

/-- 点数的复值读数：`N_r = q^r + 1 + Σ_φ BQ(kummerRes φ D) r`。 -/
noncomputable def NK (r : ℕ) : ℂ :=
  (Fintype.card k : ℂ) ^ r + 1
    + ∑ φ ∈ sK (k := k) (m := m), BQ (kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X])) r

/-- 点数级数 `Σ N_r u^r/r`。 -/
noncomputable def SSKser : ℂ⟦X⟧ :=
  PowerSeries.mk fun r => if r = 0 then 0 else NK (k := k) (m := m) r / (r : ℂ)

/-- 点数级数的导数 `Σ N_{r+1} u^r`。 -/
noncomputable def SKderiv : ℂ⟦X⟧ :=
  PowerSeries.mk fun r => NK (k := k) (m := m) (r + 1)

/-- 分子的对数导数级数：`Σ_φ a_φ·Gs(−a_φ)`。 -/
noncomputable def BKderiv : ℂ⟦X⟧ :=
  ∑ φ ∈ sK (k := k) (m := m), PowerSeries.C (aK φ) * Gs (-(aK φ))

/-- 点数定义的 zeta 函数：`Z_C = exp(Σ N_r u^r/r)`。 -/
noncomputable def ZKser : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (SSKser (k := k) (m := m))

/-- 有理函数一侧：`LK(u)·(1−u)⁻¹·(1−qu)⁻¹`。 -/
noncomputable def ZratK : ℂ⟦X⟧ :=
  LKser (k := k) (m := m) * geomOne * geomGeom (Fintype.card k : ℂ)

/-! ## 导数计算 -/

/-- `d LK = LK · BKderiv`。 -/
theorem derivative_LKser :
    d⁄dX (LKser (k := k) (m := m))
      = LKser (k := k) (m := m) * BKderiv (k := k) (m := m) := by
  rw [LKser, BKderiv, derivative_prod_eq_mul_sum (sK (k := k) (m := m))
    (fun φ => 1 + PowerSeries.C (aK φ) * PowerSeries.X) (fun φ => Gs (-(aK φ)))
    (fun φ _ => by
      have h := Gs_mul_one_sub (-(aK φ))
      rw [map_neg] at h
      rw [show (1 : ℂ⟦X⟧) - (-PowerSeries.C (aK φ)) * PowerSeries.X
        = 1 + PowerSeries.C (aK φ) * PowerSeries.X by ring] at h
      rwa [mul_comm] at h)]
  congr 1
  refine Finset.sum_congr rfl (fun φ _ => ?_)
  rw [derivative_linear]

/-- `K1` 的幂和读数：`a_φ = A_1(φ)` 时 `BQ r = −(−a_φ)^r`。 -/
theorem BQ_threePoint_eq (φ : Xm k m) (hφ : φ.1 ≠ 1) (r : ℕ) (hr : 1 ≤ r) :
    BQ (kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X])) r = -(-(aK φ))^r := by
  have hχ1 : kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X]) 1 = 1 := kummerRes_one φ.1 _
  have hdeg : (Polynomial.X * (Polynomial.X - 1) : k[X]).natDegree = 2 := by
    have h2 : (Polynomial.X - 1 : k[X]) ≠ 0 := by
      simpa using (Polynomial.monic_X_sub_C (1 : k)).ne_zero
    rw [natDegree_mul (Polynomial.monic_X.ne_zero) h2, Polynomial.natDegree_X,
      show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_X_sub_C]
  have hχmul : ∀ P Q : k[X],
      kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X]) (P * Q)
        = kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X]) P * kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X]) Q :=
    fun P Q => kummerRes_mul φ.1 _ P Q (by rw [hdeg]; norm_num)
  have hA : ∀ n : ℕ, 2 ≤ n → AQ (kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X])) n = 0 :=
    fun n hn => AQ_threePoint_eq_zero φ.1 hφ hn
  exact BQ_of_AQ_zero (kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X])) hχ1 hχmul (a := aK φ) rfl hA r hr

/-- **`SKderiv` 的分解**：`SKderiv = BKderiv + geomOne + q·geomGeom q`。 -/
theorem SKderiv_eq :
    SKderiv (k := k) (m := m)
      = BKderiv (k := k) (m := m) + geomOne
        + PowerSeries.C (Fintype.card k : ℂ) * geomGeom (Fintype.card k : ℂ) := by
  have hL : ∀ r : ℕ, PowerSeries.coeff r (SKderiv (k := k) (m := m))
      = NK (k := k) (m := m) (r + 1) := by
    intro r
    rw [SKderiv, PowerSeries.coeff_mk]
  have hB : ∀ r : ℕ, PowerSeries.coeff r (BKderiv (k := k) (m := m))
      = ∑ φ ∈ sK (k := k) (m := m), aK φ * (-(aK φ))^r := by
    intro r
    rw [BKderiv, map_sum]
    exact Finset.sum_congr rfl (fun φ _ => by
      rw [PowerSeries.coeff_C_mul, coeff_Gs])
  have hN : ∀ r : ℕ, NK (k := k) (m := m) (r + 1)
      = (Fintype.card k : ℂ) ^ (r + 1) + 1
        + ∑ φ ∈ sK (k := k) (m := m), aK φ * (-(aK φ))^r := by
    intro r
    rw [NK]
    congr 1
    refine Finset.sum_congr rfl (fun φ hφ => ?_)
    rw [sK, Finset.mem_erase] at hφ
    obtain ⟨hne, -⟩ := hφ
    have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
    rw [BQ_threePoint_eq φ hφ1 (r + 1) (by omega), pow_succ]
    ring
  ext r
  rw [hL r, hN r, map_add, map_add, hB r, geomOne_eq_Gs, geomGeom_eq_Gs,
    PowerSeries.coeff_C_mul, coeff_Gs, coeff_Gs, pow_succ]
  ring

/-! ## zeta 闭式 -/

/-- 点数级数的导数等于 `SKderiv`。 -/
theorem derivative_SSKser :
    d⁄dX (SSKser (k := k) (m := m)) = SKderiv (k := k) (m := m) := by
  ext n
  rw [PowerSeries.coeff_derivative, SSKser, PowerSeries.coeff_mk, SKderiv,
    PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

theorem hasSubst_SSKser : HasSubst (SSKser (k := k) (m := m)) :=
  HasSubst.of_constantCoeff_zero' (by simp [SSKser])

/-- `ZKser` 满足 `f' = SKderiv · f`。 -/
theorem derivative_ZKser :
    d⁄dX (ZKser (k := k) (m := m))
      = SKderiv (k := k) (m := m) * ZKser (k := k) (m := m) := by
  rw [ZKser, PowerSeries.derivative_subst (hasSubst_SSKser (k := k) (m := m)),
    PowerSeries.derivative_exp, derivative_SSKser, mul_comm]

/-- `ZratK` 满足同一 ODE `f' = SKderiv · f`。 -/
theorem derivative_ZratK :
    d⁄dX (ZratK (k := k) (m := m))
      = SKderiv (k := k) (m := m) * ZratK (k := k) (m := m) := by
  have hd1 : (d⁄dX (LKser (k := k) (m := m) * geomOne
      * geomGeom (Fintype.card k : ℂ)) : ℂ⟦X⟧)
      = (d⁄dX (LKser (k := k) (m := m))) * geomOne * geomGeom (Fintype.card k : ℂ)
        + LKser (k := k) (m := m) * (geomOne * geomOne) * geomGeom (Fintype.card k : ℂ)
        + LKser (k := k) (m := m) * geomOne
            * (PowerSeries.C (Fintype.card k : ℂ)
              * (geomGeom (Fintype.card k : ℂ) * geomGeom (Fintype.card k : ℂ))) := by
    rw [Derivation.leibniz, Derivation.leibniz, deriv_geomOne, deriv_geomGeom]
    simp only [smul_eq_mul]
    ring
  rw [ZratK, hd1, derivative_LKser, SKderiv_eq]
  ring

theorem constantCoeff_SSKser : PowerSeries.constantCoeff (SSKser (k := k) (m := m)) = 0 := by
  simp [SSKser]

theorem constantCoeff_ZKser : PowerSeries.constantCoeff (ZKser (k := k) (m := m)) = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (a := SSKser (k := k) (m := m)) (constantCoeff_SSKser (k := k) (m := m))
    (PowerSeries.exp ℂ)
  rw [ZKser]
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (SSKser (k := k) (m := m)) (PowerSeries.exp ℂ)) = 1
  simpa using h

theorem constantCoeff_LKser : PowerSeries.constantCoeff (LKser (k := k) (m := m)) = 1 := by
  rw [LKser, map_prod]
  exact Finset.prod_eq_one (fun φ _ => by simp)

theorem constantCoeff_ZratK : PowerSeries.constantCoeff (ZratK (k := k) (m := m)) = 1 := by
  simp [ZratK, constantCoeff_LKser]

/-- **函数域 ζ 函数的闭式**（三点覆盖）：
`Z_C(u) = LK(u)·(1−u)⁻¹·(1−qu)⁻¹`。 -/
theorem ZKser_eq_ratio :
    ZKser (k := k) (m := m) = ZratK (k := k) (m := m) :=
  eq_of_derivative_eq_mul (derivative_ZKser (k := k) (m := m))
    (derivative_ZratK (k := k) (m := m))
    (by rw [constantCoeff_ZKser, constantCoeff_ZratK])

/-- 消去分母：`Z_C(u)·(1−u)(1−qu) = LK(u)`。 -/
theorem ZKser_mul_denom :
    ZKser (k := k) (m := m)
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LKser (k := k) (m := m) := by
  rw [ZKser_eq_ratio, ZratK]
  have h1 : (geomOne : ℂ⟦X⟧) * (1 - PowerSeries.X) = 1 := by
    rw [geomOne_eq_Gs]
    simpa using Gs_mul_one_sub (1 : ℂ)
  have hq : geomGeom (Fintype.card k : ℂ)
      * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X) = 1 := by
    rw [geomGeom_eq_Gs]
    exact Gs_mul_one_sub _
  calc LKser (k := k) (m := m) * geomOne * geomGeom (Fintype.card k : ℂ)
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LKser (k := k) (m := m) * ((geomOne : ℂ⟦X⟧) * (1 - PowerSeries.X))
          * (geomGeom (Fintype.card k : ℂ)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X)) := by
        ring
    _ = LKser (k := k) (m := m) := by rw [h1, hq]; ring

end Kummer
end FormalDerivativeRiemann
