import FormalDerivativeRiemann.KummerQuadraticZeta

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三次 L 因子的幂和机器与 zeta 闭式（逻辑块 S6a）

S5c-2a 的二次 L 机器（`A_n = 0, n ≥ 3`）推广到**三次 L 因子**

`L_φ(u) = 1 + A_1 u + A_2 u² + A_3 u³`

（对应 `D` 有 4 个互异根、L 因子次数 ≤ 3 的 `d = 4` 情形）。本文件只做
无条件的代数部分：

* `BQ_cubic_of_AQ_zero`：Newton 递推
  `B_1 = a`、`B_2 = 2b − a²`、`B_3 = 3c − 3ab + a³`、
  `B_n = −a B_{n−1} − b B_{n−2} − c B_{n−3}`（`n ≥ 4`）；
* `LserCubic_mul_BserK`：`L_φ · B_φ = L_φ′`；
* `ZKserG_eq_ratio_cubic`：
  `exp(Σ N_r u^r/r) = ∏_{φ≠1}(1 + A_1 u + A_2 u² + A_3 u³)·(1−u)⁻¹·(1−qu)⁻¹`，
  `N_r = q^r + 1 + Σ_φ BQ_φ(r)`。

`A_3` 的模长/相位（即缺口 2 的研究级输入）不在本块中，由后续块以显式假设接入。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## Newton 递推：三次 L 的幂和读数 -/

/-- **三次 L 的幂和读数**：`A_0 = 1`、`A_1 = a`、`A_2 = b`、`A_3 = c`、`A_n = 0 (n ≥ 4)` 时

* `B_1 = a`；
* `B_2 = 2b − a²`；
* `B_3 = 3c − 3ab + a³`；
* `B_n = −a·B_{n−1} − b·B_{n−2} − c·B_{n−3}`（`n ≥ 4`）。

即 `B_r = −(α_1^r + α_2^r + α_3^r)`，其中 `1 + a u + b u² + c u³ = ∏(1 − α_i u)`。 -/
theorem BQ_cubic_of_AQ_zero (χ : k[X] → ℂ) (hχ1 : χ 1 = 1)
    (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q) {a b c : ℂ}
    (hA1 : AQ χ 1 = a) (hA2 : AQ χ 2 = b) (hA3 : AQ χ 3 = c)
    (hA : ∀ n : ℕ, 4 ≤ n → AQ χ n = 0) :
    BQ χ 1 = a ∧ BQ χ 2 = 2 * b - a ^ 2 ∧
      BQ χ 3 = 3 * c - 3 * a * b + a ^ 3 ∧
      ∀ n : ℕ, 4 ≤ n →
        BQ χ n = -a * BQ χ (n - 1) - b * BQ χ (n - 2) - c * BQ χ (n - 3) := by
  classical
  have hA0 : AQ χ 0 = 1 := AQ_zero χ hχ1
  have hB1 : BQ χ 1 = a := by
    have hrec := double_countingQ hχ1 hχmul 1 (by omega)
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul,
      Nat.sub_self, hA0, mul_one] at hrec
    rw [← hrec, hA1]
  have hB2 : BQ χ 2 = 2 * b - a ^ 2 := by
    have hrec := double_countingQ hχ1 hχmul 2 (by norm_num)
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at hrec
    rw [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl,
      hA0, hA1, hA2, hB1, mul_one] at hrec
    linear_combination -hrec
  have hB3 : BQ χ 3 = 3 * c - 3 * a * b + a ^ 3 := by
    have hrec := double_countingQ hχ1 hχmul 3 (by norm_num)
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton] at hrec
    rw [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
      show (3 : ℕ) - 3 = 0 from rfl,
      hA0, hA1, hA2, hA3, hB1, hB2, mul_one] at hrec
    linear_combination -hrec
  refine ⟨hB1, hB2, hB3, fun n hn => ?_⟩
  have hrec := double_countingQ hχ1 hχmul n (by omega)
  rw [hA n hn, mul_zero] at hrec
  have hmem_n : n ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc]; exact ⟨by omega, le_rfl⟩
  rw [← Finset.add_sum_erase (Finset.Icc 1 n)
    (fun j => BQ χ j * AQ χ (n - j)) hmem_n] at hrec
  rw [show n - n = 0 from by omega, hA0, mul_one] at hrec
  have hmem_n1 : n - 1 ∈ (Finset.Icc 1 n).erase n := by
    rw [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨by omega, by omega, by omega⟩
  rw [← Finset.add_sum_erase ((Finset.Icc 1 n).erase n)
    (fun j => BQ χ j * AQ χ (n - j)) hmem_n1] at hrec
  rw [show n - (n - 1) = 1 from by omega, hA1] at hrec
  have hmem_n2 : n - 2 ∈ ((Finset.Icc 1 n).erase n).erase (n - 1) := by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨by omega, by omega, by omega, by omega⟩
  rw [← Finset.add_sum_erase (((Finset.Icc 1 n).erase n).erase (n - 1))
    (fun j => BQ χ j * AQ χ (n - j)) hmem_n2] at hrec
  rw [show n - (n - 2) = 2 from by omega, hA2] at hrec
  have hmem_n3 : n - 3 ∈ (((Finset.Icc 1 n).erase n).erase (n - 1)).erase (n - 2) := by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  rw [← Finset.add_sum_erase ((((Finset.Icc 1 n).erase n).erase (n - 1)).erase (n - 2))
    (fun j => BQ χ j * AQ χ (n - j)) hmem_n3] at hrec
  rw [show n - (n - 3) = 3 from by omega, hA3] at hrec
  have hrest : (∑ j ∈ (((((Finset.Icc 1 n).erase n).erase (n - 1)).erase (n - 2)).erase (n - 3)),
      BQ χ j * AQ χ (n - j)) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
      Finset.mem_Icc] at hj
    obtain ⟨hjn3, hjn2, hjn1, hjn, h1j, hjnle⟩ := hj
    have hge : 4 ≤ n - j := by omega
    rw [hA (n - j) hge, mul_zero]
  rw [hrest, add_zero] at hrec
  linear_combination -hrec

/-! ## 单特征的三次 L 级数 -/

/-- 单特征的三次 L 级数：`L_φ(u) = 1 + A_1 u + A_2 u² + A_3 u³`。 -/
noncomputable def LserCubic (φ : Xm k m) (D : k[X]) : ℂ⟦X⟧ :=
  1 + PowerSeries.C (AQ (kummerRes φ.1 D) 1) * PowerSeries.X
    + PowerSeries.C (AQ (kummerRes φ.1 D) 2) * PowerSeries.X ^ 2
    + PowerSeries.C (AQ (kummerRes φ.1 D) 3) * PowerSeries.X ^ 3

/-- 系数与 Euler 系数一致（`A_n = 0`，`n ≥ 4`）。 -/
theorem coeff_LserCubic {φ : Xm k m} {D : k[X]}
    (hvan : ∀ n : ℕ, 4 ≤ n → AQ (kummerRes φ.1 D) n = 0) (n : ℕ) :
    PowerSeries.coeff n (LserCubic φ D) = AQ (kummerRes φ.1 D) n := by
  have h0 : AQ (kummerRes φ.1 D) 0 = 1 := AQ_zero _ (kummerRes_one φ.1 D)
  rcases n with _ | _ | _ | _ | k
  · simp [LserCubic, h0]
  · simp [LserCubic]
  · simp [LserCubic]
  · simp [LserCubic]
  · rw [hvan (k + 4) (by omega)]
    have h1 : PowerSeries.coeff (k + 4) (1 : ℂ⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one]
      simp
    have h2 : PowerSeries.coeff (k + 4)
        (PowerSeries.C (AQ (kummerRes φ.1 D) 1) * PowerSeries.X) = 0 := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      simp [show k + 4 ≠ 1 from by omega]
    have h3 : PowerSeries.coeff (k + 4)
        (PowerSeries.C (AQ (kummerRes φ.1 D) 2) * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [show k + 4 ≠ 2 from by omega]
    have h4 : PowerSeries.coeff (k + 4)
        (PowerSeries.C (AQ (kummerRes φ.1 D) 3) * PowerSeries.X ^ 3) = 0 := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [show k + 4 ≠ 3 from by omega]
    rw [LserCubic, map_add, map_add, map_add, h1, h2, h3, h4]
    ring

/-- **`L_φ · B_φ = L_φ′`**（`double_countingQ` 的生成函数形式，三次 L 版）。 -/
theorem LserCubic_mul_BserK (φ : Xm k m) (D : k[X]) (hD : 0 < D.natDegree)
    (hvan : ∀ n : ℕ, 4 ≤ n → AQ (kummerRes φ.1 D) n = 0) :
    LserCubic φ D * BserK φ D = d⁄dX (LserCubic φ D) := by
  have hχ1 : kummerRes φ.1 D 1 = 1 := kummerRes_one φ.1 D
  have hχmul : ∀ P Q : k[X],
      kummerRes φ.1 D (P * Q) = kummerRes φ.1 D P * kummerRes φ.1 D Q :=
    fun P Q => kummerRes_mul φ.1 D P Q hD
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  have hterm : (∑ q ∈ Finset.antidiagonal n,
        PowerSeries.coeff q.1 (LserCubic φ D) * PowerSeries.coeff q.2 (BserK φ D))
      = ∑ q ∈ Finset.antidiagonal n,
          AQ (kummerRes φ.1 D) q.1 * BQ (kummerRes φ.1 D) (q.2 + 1) := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [coeff_LserCubic hvan, BserK, PowerSeries.coeff_mk]
  rw [hterm, sum_antidiag_eq_sum_Icc]
  have hdc := double_countingQ hχ1 hχmul (n + 1) (by omega)
  rw [← hdc, coeff_LserCubic hvan]
  push_cast
  ring

/-! ## 乘积与 zeta 右侧 -/

/-- 三次 L 分子（幂级数形式）：`∏_{φ≠1}(1 + A_1 u + A_2 u² + A_3 u³)`。 -/
noncomputable def LKserCubic (D : k[X]) : ℂ⟦X⟧ :=
  ∏ φ ∈ sK (k := k) (m := m), LserCubic φ D

/-- 三次 L 的对数导数级数：`Σ_φ Σ_r BQ_φ(r+1) u^r`。 -/
noncomputable def BKderivCubic (D : k[X]) : ℂ⟦X⟧ :=
  ∑ φ ∈ sK (k := k) (m := m), BserK φ D

/-- `d LKserCubic = LKserCubic · BKderivCubic`。 -/
theorem derivative_LKserCubic (D : k[X]) (hD : 0 < D.natDegree)
    (hvan : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 4 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    d⁄dX (LKserCubic (k := k) (m := m) D)
      = LKserCubic (k := k) (m := m) D * BKderivCubic (k := k) (m := m) D := by
  rw [LKserCubic, BKderivCubic]
  refine derivative_prod_eq_mul_sum_of_deriv _ _ _
    (fun φ hφ => (LserCubic_mul_BserK φ D hD (hvan φ hφ)).symm)

/-- **`SKderivG` 的分解（三次 L）**：
`SKderivG = BKderivCubic + geomOne + q·geomGeom q`。 -/
theorem SKderivG_eq_cubic (D : k[X]) :
    SKderivG (k := k) (m := m) D
      = BKderivCubic (k := k) (m := m) D + geomOne
        + PowerSeries.C (Fintype.card k : ℂ) * geomGeom (Fintype.card k : ℂ) := by
  have hL : ∀ r : ℕ, PowerSeries.coeff r (SKderivG (k := k) (m := m) D)
      = NKG (k := k) (m := m) D (r + 1) := by
    intro r
    rw [SKderivG, PowerSeries.coeff_mk]
  have hB : ∀ r : ℕ, PowerSeries.coeff r (BKderivCubic (k := k) (m := m) D)
      = ∑ φ ∈ sK (k := k) (m := m), BQ (kummerRes φ.1 D) (r + 1) := by
    intro r
    rw [BKderivCubic, map_sum]
    exact Finset.sum_congr rfl (fun φ _ => by rw [BserK, PowerSeries.coeff_mk])
  ext r
  rw [hL r, NKG, map_add, map_add, hB r, geomOne_eq_Gs, geomGeom_eq_Gs,
    PowerSeries.coeff_C_mul, coeff_Gs, coeff_Gs, pow_succ]
  ring

/-- 三次 L 的 zeta 有理侧：`∏(1 + A_1 u + A_2 u² + A_3 u³)·(1−u)⁻¹·(1−qu)⁻¹`。 -/
noncomputable def ZratCubic (D : k[X]) : ℂ⟦X⟧ :=
  LKserCubic (k := k) (m := m) D * geomOne * geomGeom (Fintype.card k : ℂ)

/-- `ZratCubic` 满足同一 ODE `f′ = SKderivG · f`。 -/
theorem derivative_ZratCubic (D : k[X]) (hD : 0 < D.natDegree)
    (hvan : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 4 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    d⁄dX (ZratCubic (k := k) (m := m) D)
      = SKderivG (k := k) (m := m) D * ZratCubic (k := k) (m := m) D := by
  have hd1 : (d⁄dX (LKserCubic (k := k) (m := m) D * geomOne
      * geomGeom (Fintype.card k : ℂ)) : ℂ⟦X⟧)
      = (d⁄dX (LKserCubic (k := k) (m := m) D)) * geomOne
          * geomGeom (Fintype.card k : ℂ)
        + LKserCubic (k := k) (m := m) D * (geomOne * geomOne)
            * geomGeom (Fintype.card k : ℂ)
        + LKserCubic (k := k) (m := m) D * geomOne
            * (PowerSeries.C (Fintype.card k : ℂ)
              * (geomGeom (Fintype.card k : ℂ) * geomGeom (Fintype.card k : ℂ))) := by
    rw [Derivation.leibniz, Derivation.leibniz, deriv_geomOne, deriv_geomGeom]
    simp only [smul_eq_mul]
    ring
  rw [ZratCubic, hd1, derivative_LKserCubic D hD hvan, SKderivG_eq_cubic]
  ring

theorem constantCoeff_LserCubic (φ : Xm k m) (D : k[X]) :
    PowerSeries.constantCoeff (LserCubic φ D) = 1 := by
  simp [LserCubic]

theorem constantCoeff_LKserCubic (D : k[X]) :
    PowerSeries.constantCoeff (LKserCubic (k := k) (m := m) D) = 1 := by
  rw [LKserCubic, map_prod]
  exact Finset.prod_eq_one (fun φ _ => constantCoeff_LserCubic φ D)

theorem constantCoeff_ZratCubic (D : k[X]) :
    PowerSeries.constantCoeff (ZratCubic (k := k) (m := m) D) = 1 := by
  simp [ZratCubic, constantCoeff_LKserCubic]

/-- **三次 L 的 zeta 闭式**（一般 `D`，`A_n = 0 (n ≥ 4)`）：
`exp(Σ N_r u^r/r) = ∏_{φ≠1}(1 + A_1 u + A_2 u² + A_3 u³)·(1−u)⁻¹·(1−qu)⁻¹`。 -/
theorem ZKserG_eq_ratio_cubic (D : k[X]) (hD : 0 < D.natDegree)
    (hvan : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 4 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    ZKserG (k := k) (m := m) D = ZratCubic (k := k) (m := m) D :=
  eq_of_derivative_eq_mul (derivative_ZKserG (k := k) (m := m) D)
    (derivative_ZratCubic D hD hvan)
    (by rw [constantCoeff_ZKserG, constantCoeff_ZratCubic])

end Kummer
end FormalDerivativeRiemann
