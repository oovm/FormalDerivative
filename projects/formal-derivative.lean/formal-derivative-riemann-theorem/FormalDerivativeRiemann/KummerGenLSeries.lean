import FormalDerivativeRiemann.KummerSplitLeadGen
import FormalDerivativeRiemann.KummerQuadraticZeta
import FormalDerivativeRiemann.KummerSplitVanishing
import FormalDerivativeRiemann.KummerThreePointGeneralZeta

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意次数 L 因子的 zeta 闭式（逻辑块 S6f）

把 S5c-2a（二次 L）与 S6a（三次 L）的 zeta 闭式推广到**任意次数上界 `r`**：

设 `∀ φ≠1, A_n(φ) = 0` 对 `n ≥ r`。则

* `LpolyGenR` / `LserGenR`：`L_φ(u) = Σ_{n<r} A_n u^n`；
* `coeff_LserGenR`：`[u^n] L_φ = A_n`（全 `n`）；
* `LserGenR_mul_BserK`：`L_φ · B_φ = L_φ′`（`double_countingQ` 的生成函数形式）；
* `ZKserG_eq_ratio_gen`：
  `exp(ΣN_r u^r/r) = ∏_{φ≠1} L_φ(u) · (1−u)⁻¹ · (1−qu)⁻¹`；
* `ZKserG_eq_ratio_split_gen`：**分裂任意次数 `d` 的模**的实例
  （`A_n = 0 (n ≥ d)` 由 S2 的 `AQ_kummer_split_eq_zero` 提供，
  对任意 `m` 与任意 `d ≥ 1` 成立）。

配合 S6e 的首项系数（`d ≡ 1 mod 3` 时 `‖A_{d−1}‖ = q^{(d−1)/2}`），
分裂 Kummer 覆盖的 zeta 分子已完全显式；唯一剩余输入是逐根上界。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## 任意次数的 L 多项式与级数 -/

/-- `L_φ` 的多项式形式：`Σ_{n<r} A_n X^n`。 -/
noncomputable def LpolyGenR (φ : Xm k m) (D : k[X]) (r : ℕ) : ℂ[X] :=
  ∑ n ∈ Finset.range r,
    Polynomial.C (AQ (kummerRes φ.1 D) n) * Polynomial.X ^ n

/-- 系数：`[X^n] L_φ = if n < r then A_n else 0`。 -/
theorem coeff_LpolyGenR (φ : Xm k m) (D : k[X]) (r n : ℕ) :
    (LpolyGenR φ D r).coeff n
      = if n < r then AQ (kummerRes φ.1 D) n else 0 := by
  classical
  have hsum : ∀ s : Finset ℕ,
      (∑ k ∈ s, Polynomial.C (AQ (kummerRes φ.1 D) k) * Polynomial.X ^ k).coeff n
        = ∑ k ∈ s, (if n = k then AQ (kummerRes φ.1 D) k else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih,
        Polynomial.coeff_C_mul_X_pow]
  rw [LpolyGenR, hsum, Finset.sum_ite_eq]
  simp only [Finset.mem_range]

/-- `L_φ` 的幂级数形式。 -/
noncomputable def LserGenR (φ : Xm k m) (D : k[X]) (r : ℕ) : ℂ⟦X⟧ :=
  (LpolyGenR φ D r : ℂ[X])

/-- 系数与 Euler 系数一致（`A_n = 0`，`n ≥ r`）。 -/
theorem coeff_LserGenR {φ : Xm k m} {D : k[X]} {r : ℕ}
    (hvan : ∀ n : ℕ, r ≤ n → AQ (kummerRes φ.1 D) n = 0) (n : ℕ) :
    PowerSeries.coeff n (LserGenR φ D r) = AQ (kummerRes φ.1 D) n := by
  rw [LserGenR, Polynomial.coeff_coe, coeff_LpolyGenR]
  by_cases h : n < r
  · rw [if_pos h]
  · rw [if_neg h, hvan n (by omega)]

/-- **`L_φ · B_φ = L_φ′`**（任意次数上界）。 -/
theorem LserGenR_mul_BserK (φ : Xm k m) (D : k[X]) (hD : 0 < D.natDegree) {r : ℕ}
    (hvan : ∀ n : ℕ, r ≤ n → AQ (kummerRes φ.1 D) n = 0) :
    LserGenR φ D r * BserK φ D = d⁄dX (LserGenR φ D r) := by
  have hχ1 : kummerRes φ.1 D 1 = 1 := kummerRes_one φ.1 D
  have hχmul : ∀ P Q : k[X],
      kummerRes φ.1 D (P * Q) = kummerRes φ.1 D P * kummerRes φ.1 D Q :=
    fun P Q => kummerRes_mul φ.1 D P Q hD
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  have hterm : (∑ q ∈ Finset.antidiagonal n,
        PowerSeries.coeff q.1 (LserGenR φ D r) * PowerSeries.coeff q.2 (BserK φ D))
      = ∑ q ∈ Finset.antidiagonal n,
          AQ (kummerRes φ.1 D) q.1 * BQ (kummerRes φ.1 D) (q.2 + 1) := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [coeff_LserGenR hvan, BserK, PowerSeries.coeff_mk]
  rw [hterm, sum_antidiag_eq_sum_Icc]
  have hdc := double_countingQ hχ1 hχmul (n + 1) (by omega)
  rw [← hdc, coeff_LserGenR hvan]
  push_cast
  ring

/-! ## 乘积、有理侧与 zeta 闭式 -/

/-- 分子：`∏_{φ≠1} L_φ`。 -/
noncomputable def LKserGenR (D : k[X]) (r : ℕ) : ℂ⟦X⟧ :=
  ∏ φ ∈ sK (k := k) (m := m), LserGenR φ D r

/-- `d LKserGenR = LKserGenR · Σ_φ (L_φ′/L_φ)`。 -/
theorem derivative_LKserGenR (D : k[X]) (hD : 0 < D.natDegree) {r : ℕ}
    (hvan : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, r ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    d⁄dX (LKserGenR (k := k) (m := m) D r)
      = LKserGenR (k := k) (m := m) D r * BKderivQuad (k := k) (m := m) D := by
  rw [LKserGenR, BKderivQuad]
  refine derivative_prod_eq_mul_sum_of_deriv _ _ _
    (fun φ hφ => (LserGenR_mul_BserK φ D hD (hvan φ hφ)).symm)

/-- 有理侧：`∏_{φ≠1} L_φ · (1−u)⁻¹ · (1−qu)⁻¹`。 -/
noncomputable def ZratGenR (D : k[X]) (r : ℕ) : ℂ⟦X⟧ :=
  LKserGenR (k := k) (m := m) D r * geomOne * geomGeom (Fintype.card k : ℂ)

/-- `ZratGenR` 满足 ODE `f′ = SKderivG · f`。 -/
theorem derivative_ZratGenR (D : k[X]) (hD : 0 < D.natDegree) {r : ℕ}
    (hvan : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, r ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    d⁄dX (ZratGenR (k := k) (m := m) D r)
      = SKderivG (k := k) (m := m) D * ZratGenR (k := k) (m := m) D r := by
  have hd1 : (d⁄dX (LKserGenR (k := k) (m := m) D r * geomOne
      * geomGeom (Fintype.card k : ℂ)) : ℂ⟦X⟧)
      = (d⁄dX (LKserGenR (k := k) (m := m) D r)) * geomOne
          * geomGeom (Fintype.card k : ℂ)
        + LKserGenR (k := k) (m := m) D r * (geomOne * geomOne)
            * geomGeom (Fintype.card k : ℂ)
        + LKserGenR (k := k) (m := m) D r * geomOne
            * (PowerSeries.C (Fintype.card k : ℂ)
              * (geomGeom (Fintype.card k : ℂ) * geomGeom (Fintype.card k : ℂ))) := by
    rw [Derivation.leibniz, Derivation.leibniz, deriv_geomOne, deriv_geomGeom]
    simp only [smul_eq_mul]
    ring
  rw [ZratGenR, hd1, derivative_LKserGenR D hD hvan, SKderivG_eq_quad]
  ring

theorem constantCoeff_LserGenR (φ : Xm k m) (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.constantCoeff (LserGenR φ D r) = 1 := by
  have h0 : PowerSeries.coeff 0 (LserGenR φ D r) = AQ (kummerRes φ.1 D) 0 := by
    rw [LserGenR, Polynomial.coeff_coe, coeff_LpolyGenR, if_pos (by omega : 0 < r)]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, h0,
    AQ_zero _ (kummerRes_one φ.1 D)]

theorem constantCoeff_LKserGenR (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.constantCoeff (LKserGenR (k := k) (m := m) D r) = 1 := by
  rw [LKserGenR, map_prod]
  exact Finset.prod_eq_one (fun φ _ => constantCoeff_LserGenR φ D hr)

theorem constantCoeff_ZratGenR (D : k[X]) {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.constantCoeff (ZratGenR (k := k) (m := m) D r) = 1 := by
  simp [ZratGenR, constantCoeff_LKserGenR D hr]

/-- **任意次数 L 因子的 zeta 闭式**：
`exp(ΣN_r u^r/r) = ∏_{φ≠1}(Σ_{n<r}A_n u^n)·(1−u)⁻¹·(1−qu)⁻¹`。 -/
theorem ZKserG_eq_ratio_gen (D : k[X]) (hD : 0 < D.natDegree) {r : ℕ} (hr : 1 ≤ r)
    (hvan : ∀ φ ∈ sK (k := k) (m := m), ∀ n : ℕ, r ≤ n →
      AQ (kummerRes φ.1 D) n = 0) :
    ZKserG (k := k) (m := m) D = ZratGenR (k := k) (m := m) D r :=
  eq_of_derivative_eq_mul (derivative_ZKserG (k := k) (m := m) D)
    (derivative_ZratGenR D hD hvan)
    (by rw [constantCoeff_ZKserG, constantCoeff_ZratGenR D hr])

/-! ## 分裂任意次数模的实例 -/

/-- **分裂任意次数 `d` 的 zeta 闭式**（`A_n = 0 (n ≥ d)` 由 S2 提供）。 -/
theorem ZKserG_eq_ratio_split_gen {d : ℕ} (hd1 : 1 ≤ d) {a : Fin d → k}
    (ha : Function.Injective a) :
    ZKserG (k := k) (m := m) (∏ i, (Polynomial.X - Polynomial.C (a i)))
      = ZratGenR (k := k) (m := m) (∏ i, (Polynomial.X - Polynomial.C (a i))) d := by
  classical
  have hDdeg : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))).natDegree = d := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero (a i))]
    simp [Finset.card_univ, Fintype.card_fin]
  refine ZKserG_eq_ratio_gen _ (by rw [hDdeg]; exact hd1) hd1 ?_
  intro φ hφ n hn
  rw [sK, Finset.mem_erase] at hφ
  obtain ⟨hne, -⟩ := hφ
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  set s : Finset k := Finset.univ.image a with hsdef
  have hcard : s.card = d := by
    rw [hsdef, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hD : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i)))
      = ∏ x ∈ s, (Polynomial.X - Polynomial.C x) := by
    rw [hsdef, Finset.prod_image (fun x _ y _ h => ha h)]
  have hne_s : s.Nonempty := ⟨a ⟨0, by omega⟩, by
    rw [hsdef]
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  have h := AQ_kummer_split_eq_zero (s := s) hne_s φ.1 hφ1 hD (hcard ▸ hn)
  change AQ (fun f => kummerChar φ.1
    (f.resultant (∏ i, (Polynomial.X - Polynomial.C (a i))))) n = 0
  simpa only [hDdeg] using h

end Kummer
end FormalDerivativeRiemann
