import FormalDerivativeRiemann.KummerThreePointGeneralZeta
import FormalDerivativeRiemann.LInverseRoots

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 二次 L 因子的 zeta 闭式（逻辑块 S5c-2a）

`KummerThreePointGeneralZeta` 的闭式要求每个非平凡扭特征的 Euler 系数在
`n ≥ 2` 处消失（线性 `L` 因子）。本文件把同一套对数导数机器推广到
**二次 L 因子**：只假设

* `0 < D.natDegree`（结式乘法性）；
* `∀ φ≠1, ∀ n ≥ 3, A_n(φ) = 0`（L 因子次数 ≤ 2）。

于是对 `L_φ(u) = 1 + A_1 u + A_2 u²`、`B_φ(u) = Σ_r BQ(kummerRes φ D)(r+1) u^r`：

* `BQ_quadratic_of_AQ_zero`：Newton 递推
  `B_1 = a`、`B_2 = 2b − a²`、`B_n = −a B_{n−1} − b B_{n−2}`（`n ≥ 3`）；
* `LserQuad_mul_BserK`：`L_φ · B_φ = L_φ′`（`double_countingQ` 的生成函数形式）；
* `ZKserG_eq_ratio_quad`：
  `exp(Σ N_r u^r/r) = ∏_{φ≠1}(1 + A_1 u + A_2 u²)·(1−u)⁻¹·(1−qu)⁻¹`，
  `N_r = q^r + 1 + Σ_φ BQ_φ(r)`。

下一步（S5c-2b）用 S2 的 `AQ_kummer_split_eq_zero` 把 `r = 3` 分裂三次
代入该输入，得到 `L_A(u) = (1−u)(1+(1+A_1)u)` 的 zeta 闭式与 RH。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## Newton 递推：二次 L 的幂和读数 -/

/-- **二次 L 的幂和读数**：`A_0 = 1`、`A_1 = a`、`A_2 = b`、`A_n = 0 (n ≥ 3)` 时

* `B_1 = a`；
* `B_2 = 2b − a²`；
* `B_n = −a·B_{n−1} − b·B_{n−2}`（`n ≥ 3`）。

即 `B_r = −(α_1^r + α_2^r)`，其中 `1 + a u + b u² = ∏(1 − α_i u)`。 -/
theorem BQ_quadratic_of_AQ_zero (χ : k[X] → ℂ) (hχ1 : χ 1 = 1)
    (hχmul : ∀ P Q : k[X], χ (P * Q) = χ P * χ Q) {a b : ℂ}
    (hA1 : AQ χ 1 = a) (hA2 : AQ χ 2 = b)
    (hA : ∀ n : ℕ, 3 ≤ n → AQ χ n = 0) :
    BQ χ 1 = a ∧ BQ χ 2 = 2 * b - a ^ 2 ∧
      ∀ n : ℕ, 3 ≤ n → BQ χ n = -a * BQ χ (n - 1) - b * BQ χ (n - 2) := by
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
  refine ⟨hB1, hB2, fun n hn => ?_⟩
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
  have hrest : (∑ j ∈ ((((Finset.Icc 1 n).erase n).erase (n - 1)).erase (n - 2)),
      BQ χ j * AQ χ (n - j)) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc] at hj
    obtain ⟨hjn2, hjn1, hjn, h1j, hjnle⟩ := hj
    have hge : 3 ≤ n - j := by omega
    rw [hA (n - j) hge, mul_zero]
  rw [hrest, add_zero] at hrec
  linear_combination -hrec

/-! ## 单特征的二次 L 级数 -/

/-- 单特征的二次 L 级数：`L_φ(u) = 1 + A_1 u + A_2 u²`。 -/
noncomputable def LserQuad (φ : Xm k m) (D : k[X]) : ℂ⟦X⟧ :=
  1 + PowerSeries.C (AQ (kummerRes φ.1 D) 1) * PowerSeries.X
    + PowerSeries.C (AQ (kummerRes φ.1 D) 2) * PowerSeries.X ^ 2

/-- 单特征的对数导数系数序列：`Σ_r BQ(kummerRes φ D)(r+1) u^r`。 -/
noncomputable def BserK (φ : Xm k m) (D : k[X]) : ℂ⟦X⟧ :=
  PowerSeries.mk fun r => BQ (kummerRes φ.1 D) (r + 1)

/-- 系数与 Euler 系数一致（`A_n = 0`，`n ≥ 3`）。 -/
theorem coeff_LserQuad {φ : Xm k m} {D : k[X]}
    (hvan : ∀ n : ℕ, 3 ≤ n → AQ (kummerRes φ.1 D) n = 0) (n : ℕ) :
    PowerSeries.coeff n (LserQuad φ D) = AQ (kummerRes φ.1 D) n := by
  have h0 : AQ (kummerRes φ.1 D) 0 = 1 := AQ_zero _ (kummerRes_one φ.1 D)
  rcases n with _ | _ | _ | k
  · simp [LserQuad, h0]
  · simp [LserQuad]
  · simp [LserQuad]
  · rw [hvan (k + 3) (by omega)]
    have h1 : PowerSeries.coeff (k + 3) (1 : ℂ⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one]
      simp
    have h2 : PowerSeries.coeff (k + 3)
        (PowerSeries.C (AQ (kummerRes φ.1 D) 1) * PowerSeries.X) = 0 := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      simp [show k + 3 ≠ 1 from by omega]
    have h3 : PowerSeries.coeff (k + 3)
        (PowerSeries.C (AQ (kummerRes φ.1 D) 2) * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [show k + 3 ≠ 2 from by omega]
    rw [LserQuad, map_add, map_add, h1, h2, h3]
    ring

/-- **`L_φ · B_φ = L_φ′`**（`double_countingQ` 的生成函数形式，二次 L 版）。 -/
theorem LserQuad_mul_BserK (φ : Xm k m) (D : k[X]) (hD : 0 < D.natDegree)
    (hvan : ∀ n : ℕ, 3 ≤ n → AQ (kummerRes φ.1 D) n = 0) :
    LserQuad φ D * BserK φ D = d⁄dX (LserQuad φ D) := by
  have hχ1 : kummerRes φ.1 D 1 = 1 := kummerRes_one φ.1 D
  have hχmul : ∀ P Q : k[X],
      kummerRes φ.1 D (P * Q) = kummerRes φ.1 D P * kummerRes φ.1 D Q :=
    fun P Q => kummerRes_mul φ.1 D P Q hD
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  have hterm : (∑ q ∈ Finset.antidiagonal n,
        PowerSeries.coeff q.1 (LserQuad φ D) * PowerSeries.coeff q.2 (BserK φ D))
      = ∑ q ∈ Finset.antidiagonal n,
          AQ (kummerRes φ.1 D) q.1 * BQ (kummerRes φ.1 D) (q.2 + 1) := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [coeff_LserQuad hvan, BserK, PowerSeries.coeff_mk]
  rw [hterm, sum_antidiag_eq_sum_Icc]
  have hdc := double_countingQ hχ1 hχmul (n + 1) (by omega)
  rw [← hdc, coeff_LserQuad hvan]
  push_cast
  ring

/-! ## 乘积与 zeta 右侧 -/

/-- 乘积的对数导数（`d f_i = f_i · w_i` 版本）。 -/
theorem derivative_prod_eq_mul_sum_of_deriv {ι : Type*} (s : Finset ι) (f w : ι → ℂ⟦X⟧)
    (h : ∀ i ∈ s, d⁄dX (f i) = f i * w i) :
    d⁄dX (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    rw [h a (Finset.mem_insert_self a s),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    ring

/-- 二次 L 分子（幂级数形式）：`∏_{φ≠1}(1 + A_1 u + A_2 u²)`。 -/
noncomputable def LKserQuad (D : k[X]) : ℂ⟦X⟧ :=
  ∏ φ ∈ sK (k := k) (m := m), LserQuad φ D

/-- 二次 L 的对数导数级数：`Σ_φ Σ_r BQ_φ(r+1) u^r`。 -/
noncomputable def BKderivQuad (D : k[X]) : ℂ⟦X⟧ :=
  ∑ φ ∈ sK (k := k) (m := m), BserK φ D

/-- `d LKserQuad = LKserQuad · BKderivQuad`。 -/
theorem derivative_LKserQuad (D : k[X]) (hD : 0 < D.natDegree)
    (hvan : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 3 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    d⁄dX (LKserQuad (k := k) (m := m) D)
      = LKserQuad (k := k) (m := m) D * BKderivQuad (k := k) (m := m) D := by
  rw [LKserQuad, BKderivQuad]
  refine derivative_prod_eq_mul_sum_of_deriv _ _ _
    (fun φ hφ => (LserQuad_mul_BserK φ D hD (hvan φ hφ)).symm)

/-- **`SKderivG` 的分解（二次 L）**：
`SKderivG = BKderivQuad + geomOne + q·geomGeom q`。 -/
theorem SKderivG_eq_quad (D : k[X]) :
    SKderivG (k := k) (m := m) D
      = BKderivQuad (k := k) (m := m) D + geomOne
        + PowerSeries.C (Fintype.card k : ℂ) * geomGeom (Fintype.card k : ℂ) := by
  have hL : ∀ r : ℕ, PowerSeries.coeff r (SKderivG (k := k) (m := m) D)
      = NKG (k := k) (m := m) D (r + 1) := by
    intro r
    rw [SKderivG, PowerSeries.coeff_mk]
  have hB : ∀ r : ℕ, PowerSeries.coeff r (BKderivQuad (k := k) (m := m) D)
      = ∑ φ ∈ sK (k := k) (m := m), BQ (kummerRes φ.1 D) (r + 1) := by
    intro r
    rw [BKderivQuad, map_sum]
    exact Finset.sum_congr rfl (fun φ _ => by rw [BserK, PowerSeries.coeff_mk])
  ext r
  rw [hL r, NKG, map_add, map_add, hB r, geomOne_eq_Gs, geomGeom_eq_Gs,
    PowerSeries.coeff_C_mul, coeff_Gs, coeff_Gs, pow_succ]
  ring

/-- 二次 L 的 zeta 有理侧：`∏(1 + A_1 u + A_2 u²)·(1−u)⁻¹·(1−qu)⁻¹`。 -/
noncomputable def ZratQuad (D : k[X]) : ℂ⟦X⟧ :=
  LKserQuad (k := k) (m := m) D * geomOne * geomGeom (Fintype.card k : ℂ)

/-- `ZratQuad` 满足同一 ODE `f′ = SKderivG · f`。 -/
theorem derivative_ZratQuad (D : k[X]) (hD : 0 < D.natDegree)
    (hvan : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 3 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    d⁄dX (ZratQuad (k := k) (m := m) D)
      = SKderivG (k := k) (m := m) D * ZratQuad (k := k) (m := m) D := by
  have hd1 : (d⁄dX (LKserQuad (k := k) (m := m) D * geomOne
      * geomGeom (Fintype.card k : ℂ)) : ℂ⟦X⟧)
      = (d⁄dX (LKserQuad (k := k) (m := m) D)) * geomOne
          * geomGeom (Fintype.card k : ℂ)
        + LKserQuad (k := k) (m := m) D * (geomOne * geomOne)
            * geomGeom (Fintype.card k : ℂ)
        + LKserQuad (k := k) (m := m) D * geomOne
            * (PowerSeries.C (Fintype.card k : ℂ)
              * (geomGeom (Fintype.card k : ℂ) * geomGeom (Fintype.card k : ℂ))) := by
    rw [Derivation.leibniz, Derivation.leibniz, deriv_geomOne, deriv_geomGeom]
    simp only [smul_eq_mul]
    ring
  rw [ZratQuad, hd1, derivative_LKserQuad D hD hvan, SKderivG_eq_quad]
  ring

theorem constantCoeff_LserQuad (φ : Xm k m) (D : k[X]) :
    PowerSeries.constantCoeff (LserQuad φ D) = 1 := by
  simp [LserQuad]

theorem constantCoeff_LKserQuad (D : k[X]) :
    PowerSeries.constantCoeff (LKserQuad (k := k) (m := m) D) = 1 := by
  rw [LKserQuad, map_prod]
  exact Finset.prod_eq_one (fun φ _ => constantCoeff_LserQuad φ D)

theorem constantCoeff_ZratQuad (D : k[X]) :
    PowerSeries.constantCoeff (ZratQuad (k := k) (m := m) D) = 1 := by
  simp [ZratQuad, constantCoeff_LKserQuad]

/-- **二次 L 的 zeta 闭式**（一般 `D`，`A_n = 0 (n ≥ 3)`）：
`exp(Σ N_r u^r/r) = ∏_{φ≠1}(1 + A_1 u + A_2 u²)·(1−u)⁻¹·(1−qu)⁻¹`。 -/
theorem ZKserG_eq_ratio_quad (D : k[X]) (hD : 0 < D.natDegree)
    (hvan : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, 3 ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    ZKserG (k := k) (m := m) D = ZratQuad (k := k) (m := m) D :=
  eq_of_derivative_eq_mul (derivative_ZKserG (k := k) (m := m) D)
    (derivative_ZratQuad D hD hvan)
    (by rw [constantCoeff_ZKserG, constantCoeff_ZratQuad])

end Kummer
end FormalDerivativeRiemann
