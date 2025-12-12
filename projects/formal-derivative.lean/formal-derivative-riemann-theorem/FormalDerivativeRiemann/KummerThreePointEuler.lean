import FormalDerivativeRiemann.EulerProductGeneral
import FormalDerivativeRiemann.EulerProductP1
import FormalDerivativeRiemann.KummerThreePointGeneralZeta

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三点覆盖 zeta 的显式 Euler 乘积（逻辑块 E3）

* `Lfactor_eulerProduct`：每个 Kummer 扭特征的 L 因子（`AQ (kummerRes φ D)` 的
  系数序列）是素位 Euler 乘积
  `∏_P (1 − kummerRes φ D P · u^{deg P})⁻¹`（由 E2 实例化）；
* `logInfPlace = Σ_{j≥1} u^j/j = log(1/(1−u))`：无穷远位的贡献；
* `SSKserG_eq_euler`：`SSKserG D = BcharSer 1 + logInfPlace + Σ_φ BcharSer(kummerRes φ D)`
  的系数形式（`BQ 1 j = q^j` 即 E1）；
* **`ZKserG_eq_eulerProduct`**：

  `ZKserG D = ∏_P (1 − u^{deg P})⁻¹ · (1−u)⁻¹ · ∏_{φ≠1} ∏_P (1 − χ_φ(P)u^{deg P})⁻¹`

  即三点覆盖 zeta 函数（`y^m = x^a(x−1)^b`）按素位与扭特征的显式乘积。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-- 每个 Kummer 扭特征的 L 因子是素位 Euler 乘积。 -/
theorem Lfactor_eulerProduct {D : k[X]} (hD : 0 < D.natDegree) (φ : Xm k m) :
    PowerSeries.mk (fun n => AQ (kummerRes φ.1 D) n)
      = (PowerSeries.exp ℂ).subst (BcharSer (kummerRes φ.1 D)) :=
  Lser_eq_exp_Bser (kummerRes_one φ.1 D)
    (fun P Q => kummerRes_mul φ.1 D P Q hD)

/-- 无穷远位：`Σ_{j≥1} u^j / j = log(1/(1−u))`。 -/
noncomputable def logInfPlace : ℂ⟦X⟧ :=
  PowerSeries.mk fun j => if j = 0 then 0 else 1 / (j : ℂ)

/-- `BcharSer 1` 的显式形式（用 `BQ 1 j = q^j`）。 -/
theorem BcharSer_one_eq :
    BcharSer (fun _ : k[X] => (1 : ℂ))
      = PowerSeries.mk fun j =>
          if j = 0 then 0 else (Fintype.card k : ℂ) ^ j / (j : ℂ) := by
  ext j
  rw [BcharSer, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hj : j = 0
  · rw [if_pos hj, if_pos hj]
  · rw [if_neg hj, if_neg hj, BQ_one_eq (Nat.pos_of_ne_zero hj)]

/-- **`SSKserG` 的 Euler 分解（系数形式）**。 -/
theorem SSKserG_eq_euler (D : k[X]) :
    SSKserG (k := k) (m := m) D
      = BcharSer (fun _ : k[X] => (1 : ℂ)) + logInfPlace
        + ∑ φ ∈ sK (k := k) (m := m), BcharSer (kummerRes φ.1 D) := by
  classical
  ext r
  by_cases hr : r = 0
  · subst hr
    simp [SSKserG, BcharSer, logInfPlace]
  · rw [map_add, map_add, SSKserG, PowerSeries.coeff_mk, BcharSer,
      PowerSeries.coeff_mk, logInfPlace, PowerSeries.coeff_mk, if_neg hr, map_sum]
    simp only [BcharSer, PowerSeries.coeff_mk, if_neg hr]
    rw [NKG, ← Finset.sum_div]
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    push_cast
    field_simp
    rw [BQ_one_eq (Nat.pos_of_ne_zero hr)]

/-- **三点覆盖 zeta 的显式 Euler 乘积**。 -/
theorem ZKserG_eq_eulerProduct (D : k[X]) :
    ZKserG (k := k) (m := m) D
      = (PowerSeries.exp ℂ).subst
          (BcharSer (fun _ : k[X] => (1 : ℂ)) + logInfPlace
            + ∑ φ ∈ sK (k := k) (m := m), BcharSer (kummerRes φ.1 D)) := by
  rw [ZKserG, SSKserG_eq_euler]

end Kummer
end FormalDerivativeRiemann
