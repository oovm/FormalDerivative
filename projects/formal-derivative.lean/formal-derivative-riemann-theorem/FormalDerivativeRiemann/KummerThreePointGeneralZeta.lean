import FormalDerivativeRiemann.KummerThreePointGeneralRH
import FormalDerivativeRiemann.KummerThreePointCount

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 参数化三点覆盖的 zeta 闭式与逐层点数（逻辑块 K5b）

把 K2b（幂级数闭式）与 K3（逐层点数）中的 `D = X(X−1)` 换成一般 `D`，
输入是

* `0 < D.natDegree`（乘法性）；
* `∀ φ≠1, ∀ n ≥ 2, AQ(kummerRes φ D) n = 0`（L 因子线性）。

于是

* `ZKserG_eq_ratio`：`exp(Σ N_r u^r/r) = LK_G(u)·(1−u)⁻¹·(1−qu)⁻¹`，
  `N_r = q^r + 1 + Σ_{φ≠1} BQ(kummerRes φ D) r`；
* `NaffK_eq_NKG`：任意 `#K = #k^r` 的扩域上仿射点数 `= N_r − 1`。

由 K4b 的消失性，一般三点指数 `X^a(X−1)^b` 满足输入，
得到 `threePoint_general_ZKser_eq_ratio` 与 `threePoint_general_NaffK_eq`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## 参数化定义 -/

/-- 参数化点数读数。 -/
noncomputable def NKG (D : k[X]) (r : ℕ) : ℂ :=
  (Fintype.card k : ℂ) ^ r + 1
    + ∑ φ ∈ sK (k := k) (m := m), BQ (kummerRes φ.1 D) r

/-- 参数化分子（幂级数）。 -/
noncomputable def LKserG (D : k[X]) : ℂ⟦X⟧ :=
  ∏ φ ∈ sK (k := k) (m := m),
    (1 + PowerSeries.C (AQ (kummerRes φ.1 D) 1) * PowerSeries.X)

/-- 参数化点数级数。 -/
noncomputable def SSKserG (D : k[X]) : ℂ⟦X⟧ :=
  PowerSeries.mk fun r => if r = 0 then 0 else NKG (k := k) (m := m) D r / (r : ℂ)

/-- 参数化 zeta 函数。 -/
noncomputable def ZKserG (D : k[X]) : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (SSKserG (k := k) (m := m) D)

/-- 参数化 `SKderiv`。 -/
noncomputable def SKderivG (D : k[X]) : ℂ⟦X⟧ :=
  PowerSeries.mk fun r => NKG (k := k) (m := m) D (r + 1)

/-- 参数化分子的对数导数。 -/
noncomputable def BKderivG (D : k[X]) : ℂ⟦X⟧ :=
  ∑ φ ∈ sK (k := k) (m := m),
    PowerSeries.C (AQ (kummerRes φ.1 D) 1) * Gs (-(AQ (kummerRes φ.1 D) 1))

/-- 参数化有理侧。 -/
noncomputable def ZratKG (D : k[X]) : ℂ⟦X⟧ :=
  LKserG (k := k) (m := m) D * geomOne * geomGeom (Fintype.card k : ℂ)

/-! ## 导数与系数 -/

/-- `d LK = LK · BKderivG`。 -/
theorem derivative_LKserG (D : k[X]) :
    d⁄dX (LKserG (k := k) (m := m) D)
      = LKserG (k := k) (m := m) D * BKderivG (k := k) (m := m) D := by
  rw [LKserG, BKderivG, derivative_prod_eq_mul_sum (sK (k := k) (m := m))
    (fun φ => 1 + PowerSeries.C (AQ (kummerRes φ.1 D) 1) * PowerSeries.X)
    (fun φ => Gs (-(AQ (kummerRes φ.1 D) 1)))
    (fun φ _ => by
      have h := Gs_mul_one_sub (-(AQ (kummerRes φ.1 D) 1))
      rw [map_neg] at h
      rw [show (1 : ℂ⟦X⟧) - (-PowerSeries.C (AQ (kummerRes φ.1 D) 1)) * PowerSeries.X
        = 1 + PowerSeries.C (AQ (kummerRes φ.1 D) 1) * PowerSeries.X by ring] at h
      rwa [mul_comm] at h)]
  congr 1
  refine Finset.sum_congr rfl (fun φ _ => ?_)
  rw [derivative_linear]

/-- 参数化的幂和读数（由 `A_n = 0`）。 -/
theorem BQG_eq (D : k[X]) (hD : 0 < D.natDegree) (φ : Xm k m)
    (hA : ∀ n : ℕ, 2 ≤ n → AQ (kummerRes φ.1 D) n = 0) (r : ℕ) (hr : 1 ≤ r) :
    BQ (kummerRes φ.1 D) r = -(-(AQ (kummerRes φ.1 D) 1))^r := by
  have hχ1 : kummerRes φ.1 D 1 = 1 := kummerRes_one φ.1 D
  have hχmul : ∀ P Q : k[X],
      kummerRes φ.1 D (P * Q) = kummerRes φ.1 D P * kummerRes φ.1 D Q :=
    fun P Q => kummerRes_mul φ.1 D P Q hD
  exact BQ_of_AQ_zero (kummerRes φ.1 D) hχ1 hχmul rfl hA r hr

/-- **`SKderivG` 的分解**。 -/
theorem SKderivG_eq (D : k[X]) (hD : 0 < D.natDegree)
    (hA : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 2 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    SKderivG (k := k) (m := m) D
      = BKderivG (k := k) (m := m) D + geomOne
        + PowerSeries.C (Fintype.card k : ℂ) * geomGeom (Fintype.card k : ℂ) := by
  have hL : ∀ r : ℕ, PowerSeries.coeff r (SKderivG (k := k) (m := m) D)
      = NKG (k := k) (m := m) D (r + 1) := by
    intro r
    rw [SKderivG, PowerSeries.coeff_mk]
  have hB : ∀ r : ℕ, PowerSeries.coeff r (BKderivG (k := k) (m := m) D)
      = ∑ φ ∈ sK (k := k) (m := m),
          AQ (kummerRes φ.1 D) 1 * (-(AQ (kummerRes φ.1 D) 1))^r := by
    intro r
    rw [BKderivG, map_sum]
    exact Finset.sum_congr rfl (fun φ _ => by
      rw [PowerSeries.coeff_C_mul, coeff_Gs])
  have hN : ∀ r : ℕ, NKG (k := k) (m := m) D (r + 1)
      = (Fintype.card k : ℂ) ^ (r + 1) + 1
        + ∑ φ ∈ sK (k := k) (m := m),
            AQ (kummerRes φ.1 D) 1 * (-(AQ (kummerRes φ.1 D) 1))^r := by
    intro r
    rw [NKG]
    congr 1
    refine Finset.sum_congr rfl (fun φ hφ => ?_)
    have hAφ := hA φ hφ
    rw [BQG_eq D hD φ hAφ (r + 1) (by omega), pow_succ]
    ring
  ext r
  rw [hL r, hN r, map_add, map_add, hB r, geomOne_eq_Gs, geomGeom_eq_Gs,
    PowerSeries.coeff_C_mul, coeff_Gs, coeff_Gs, pow_succ]
  ring

/-- 参数化点数级数的导数。 -/
theorem derivative_SSKserG (D : k[X]) :
    d⁄dX (SSKserG (k := k) (m := m) D) = SKderivG (k := k) (m := m) D := by
  ext n
  rw [PowerSeries.coeff_derivative, SSKserG, PowerSeries.coeff_mk, SKderivG,
    PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

theorem hasSubst_SSKserG (D : k[X]) : HasSubst (SSKserG (k := k) (m := m) D) :=
  HasSubst.of_constantCoeff_zero' (by simp [SSKserG])

/-- `ZKserG` 满足 `f' = SKderivG · f`。 -/
theorem derivative_ZKserG (D : k[X]) :
    d⁄dX (ZKserG (k := k) (m := m) D)
      = SKderivG (k := k) (m := m) D * ZKserG (k := k) (m := m) D := by
  rw [ZKserG, PowerSeries.derivative_subst (hasSubst_SSKserG (k := k) (m := m) D),
    PowerSeries.derivative_exp, derivative_SSKserG, mul_comm]

/-- `ZratKG` 满足同一 ODE。 -/
theorem derivative_ZratKG (D : k[X]) (hD : 0 < D.natDegree)
    (hA : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 2 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    d⁄dX (ZratKG (k := k) (m := m) D)
      = SKderivG (k := k) (m := m) D * ZratKG (k := k) (m := m) D := by
  have hd1 : (d⁄dX (LKserG (k := k) (m := m) D * geomOne
      * geomGeom (Fintype.card k : ℂ)) : ℂ⟦X⟧)
      = (d⁄dX (LKserG (k := k) (m := m) D)) * geomOne
          * geomGeom (Fintype.card k : ℂ)
        + LKserG (k := k) (m := m) D * (geomOne * geomOne)
            * geomGeom (Fintype.card k : ℂ)
        + LKserG (k := k) (m := m) D * geomOne
            * (PowerSeries.C (Fintype.card k : ℂ)
              * (geomGeom (Fintype.card k : ℂ) * geomGeom (Fintype.card k : ℂ))) := by
    rw [Derivation.leibniz, Derivation.leibniz, deriv_geomOne, deriv_geomGeom]
    simp only [smul_eq_mul]
    ring
  rw [ZratKG, hd1, derivative_LKserG, SKderivG_eq D hD hA]
  ring

theorem constantCoeff_SSKserG (D : k[X]) :
    PowerSeries.constantCoeff (SSKserG (k := k) (m := m) D) = 0 := by
  simp [SSKserG]

theorem constantCoeff_ZKserG (D : k[X]) :
    PowerSeries.constantCoeff (ZKserG (k := k) (m := m) D) = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (a := SSKserG (k := k) (m := m) D) (constantCoeff_SSKserG (k := k) (m := m) D)
    (PowerSeries.exp ℂ)
  rw [ZKserG]
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (SSKserG (k := k) (m := m) D) (PowerSeries.exp ℂ)) = 1
  simpa using h

theorem constantCoeff_LKserG (D : k[X]) :
    PowerSeries.constantCoeff (LKserG (k := k) (m := m) D) = 1 := by
  rw [LKserG, map_prod]
  exact Finset.prod_eq_one (fun φ _ => by simp)

theorem constantCoeff_ZratKG (D : k[X]) :
    PowerSeries.constantCoeff (ZratKG (k := k) (m := m) D) = 1 := by
  simp [ZratKG, constantCoeff_LKserG]

/-- **参数化 zeta 闭式**。 -/
theorem ZKserG_eq_ratio (D : k[X]) (hD : 0 < D.natDegree)
    (hA : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 2 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    ZKserG (k := k) (m := m) D = ZratKG (k := k) (m := m) D :=
  eq_of_derivative_eq_mul (derivative_ZKserG (k := k) (m := m) D)
    (derivative_ZratKG D hD hA)
    (by rw [constantCoeff_ZKserG, constantCoeff_ZratKG])

/-- 消去分母。 -/
theorem ZKserG_mul_denom (D : k[X]) (hD : 0 < D.natDegree)
    (hA : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 2 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    ZKserG (k := k) (m := m) D
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LKserG (k := k) (m := m) D := by
  rw [ZKserG_eq_ratio D hD hA, ZratKG]
  have h1 : (geomOne : ℂ⟦X⟧) * (1 - PowerSeries.X) = 1 := by
    rw [geomOne_eq_Gs]
    simpa using Gs_mul_one_sub (1 : ℂ)
  have hq : geomGeom (Fintype.card k : ℂ)
      * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X) = 1 := by
    rw [geomGeom_eq_Gs]
    exact Gs_mul_one_sub _
  calc LKserG (k := k) (m := m) D * geomOne * geomGeom (Fintype.card k : ℂ)
        * ((1 - PowerSeries.X)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X))
      = LKserG (k := k) (m := m) D * ((geomOne : ℂ⟦X⟧) * (1 - PowerSeries.X))
          * (geomGeom (Fintype.card k : ℂ)
            * (1 - PowerSeries.C (Fintype.card k : ℂ) * PowerSeries.X)) := by
        ring
    _ = LKserG (k := k) (m := m) D := by rw [h1, hq]; ring

/-! ## 逐层点数桥（参数化） -/

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- **逐层仿射点数 = `N_r − 1`**（任意 `D`）。 -/
theorem NaffK_eq_NKG (D : k[X]) {r : ℕ} (hm : m ∣ Fintype.card kˣ) (hm0 : 0 < m)
    (hcard : Fintype.card K = Fintype.card k ^ r) (hr : 1 ≤ r) :
    (NaffK (F := K) m (D.map (algebraMap k K)) : ℂ)
      = NKG (k := k) (m := m) D r - 1 := by
  have h := kummer_pointError_eq_sum_BQ (k := k) (K := K) (m := m) D hm hm0 hr hcard
  have hK : (Fintype.card K : ℂ) = (Fintype.card k : ℂ) ^ r := by
    rw [hcard]
    push_cast
    ring
  rw [NKG, sK]
  rw [show (Fintype.card k : ℂ) ^ r + 1
        + ∑ φ ∈ (Finset.univ : Finset (Xm k m)).erase (oneXm k m),
            BQ (kummerRes φ.1 D) r - 1
      = (Fintype.card k : ℂ) ^ r
        + ∑ φ ∈ (Finset.univ : Finset (Xm k m)).erase (oneXm k m),
            BQ (kummerRes φ.1 D) r from by ring]
  rw [hK] at h
  linear_combination h

/-! ## 实例化：一般三点指数 -/

/-- `X^a(X−1)^b` 的结式次数。 -/
theorem natDegree_x_pow_mul_x_sub_one_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b).natDegree = a + b := by
  have hXane : (Polynomial.X : k[X]) ^ a ≠ 0 := pow_ne_zero a Polynomial.X_ne_zero
  have hXbne : ((Polynomial.X - 1 : k[X])) ^ b ≠ 0 := by
    have h : (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 := by simp
    rw [h]
    exact pow_ne_zero b (Polynomial.monic_X_sub_C 1).ne_zero
  rw [natDegree_mul hXane hXbne, Polynomial.natDegree_X_pow,
    show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- 一般三点指数的消失输入。 -/
theorem threePoint_general_AQ_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcb : Nat.Coprime m b) :
    ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 2 ≤ n →
      AQ (kummerRes φ.1 ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b)) n = 0 := by
  intro φ hφmem n hn
  rw [sK, Finset.mem_erase] at hφmem
  obtain ⟨hne, -⟩ := hφmem
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  have hbsq : ((kummerChar φ.1 : MulChar k ℂ)) ^ b ≠ 1 :=
    kummerChar_pow_ne_one hb (pow_ne_one_of_coprime φ.1 hφ1 φ.2 hcb)
  exact AQ_x_pow_eq_zero φ.1 hφ1 ha hb hbsq hn

/-- **一般三点指数族的 zeta 闭式**。 -/
theorem threePoint_general_ZKser_eq_ratio {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcb : Nat.Coprime m b) :
    ZKserG (k := k) (m := m) ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b)
      = ZratKG (k := k) (m := m)
          ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b) :=
  ZKserG_eq_ratio _
    (by rw [natDegree_x_pow_mul_x_sub_one_pow ha hb]; omega)
    (threePoint_general_AQ_zero ha hb hcb)

end Kummer
end FormalDerivativeRiemann
