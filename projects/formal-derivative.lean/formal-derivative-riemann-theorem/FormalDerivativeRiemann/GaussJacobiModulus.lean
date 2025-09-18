import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Gauss 和与 Jacobi 和的模长（逻辑块 F2-b）

对角曲线 `y³ = x⁴ − 1`（`F_q`，`q ≡ 1 mod 12`）的点数误差可展开为有限个
非平凡 Jacobi 和；曲线 Weil 界 `|#C − q| ≤ 6√q` 的核心输入是"每个非平凡
Jacobi 和的模长恰为 `√q`"。本文件提供两个通用引理：

* `norm_gaussSum`：`χ ≠ 1`、`ψ ≠ 1` 时 `‖gaussSum χ ψ‖ = √q`。
  证明：`gaussSum_mul_gaussSum_eq_card` 给 `τ(χ)τ(χ⁻¹,ψ⁻¹) = q`，
  而 `τ(χ⁻¹,ψ⁻¹) = conj τ(χ)`（`gaussSum_inv_eq_conj` + `gaussSum_inv_right`
  + `χ(-1)² = 1`），故 `τ·conj τ = q`，即 `‖τ‖² = q`。
* `norm_jacobiSum`：`χ, φ, χφ` 都非平凡时 `‖jacobiSum χ φ‖ = √q`。
  证明：mathlib 的 `jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum`
  给出 `J = τ(χ)τ(φ)/τ(χφ)`，三个因子的模长都是 `√q`。

两条都不依赖目标曲线的 RH，也不依赖具体的特征阶数（3、4 阶是特例）。
-/

namespace FormalDerivativeRiemann

open Finset

/-- **Gauss 和模长**：非平凡乘性特征与非平凡加性特征的 Gauss 和模长为 `√q`。 -/
theorem norm_gaussSum {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card F) := by
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hcard : gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = (Fintype.card F : ℂ) :=
    gaussSum_mul_gaussSum_eq_card hχ hprim
  have hunit : χ (-1) * χ (-1) = 1 := by
    have hmm : χ ((-1) * (-1)) = χ (-1) * χ (-1) := map_mul χ (-1) (-1)
    rw [← hmm]
    norm_num
  have hχinv : χ⁻¹ (-1) = χ (-1) := by
    rw [MulChar.inv_apply]
    norm_num
  have h3 : gaussSum χ⁻¹ ψ = χ (-1) * (starRingEnd ℂ) (gaussSum χ ψ) := gaussSum_inv_eq_conj χ ψ
  have h4 : gaussSum χ⁻¹ ψ⁻¹ = χ⁻¹ (-1) * gaussSum χ⁻¹ ψ := gaussSum_inv_right χ⁻¹ ψ
  have hconj : (starRingEnd ℂ) (gaussSum χ ψ) = gaussSum χ⁻¹ ψ⁻¹ := by
    rw [h4, h3, hχinv, ← mul_assoc, hunit, one_mul]
  have hmul : gaussSum χ ψ * (starRingEnd ℂ) (gaussSum χ ψ) = (Fintype.card F : ℂ) := by
    rw [hconj]; exact hcard
  have hns : Complex.normSq (gaussSum χ ψ) = (Fintype.card F : ℝ) := by
    have h1 : ((Complex.normSq (gaussSum χ ψ) : ℝ) : ℂ) = (Fintype.card F : ℂ) := by
      rw [← Complex.mul_conj]
      exact hmul
    exact_mod_cast h1
  have hsq : ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card F : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hns
  rw [← Real.sqrt_sq (norm_nonneg (gaussSum χ ψ)), hsq]

/-- **Jacobi 和模长**：`χ, φ, χφ` 均非平凡时 `‖J(χ,φ)‖ = √q`。 -/
theorem norm_jacobiSum {F : Type*} [Field F] [Fintype F]
    (χ φ : MulChar F ℂ) (hχ : χ ≠ 1) (hφ : φ ≠ 1) (hχφ : χ * φ ≠ 1)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    ‖jacobiSum χ φ‖ = Real.sqrt (Fintype.card F) := by
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hq : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hq hχφ hprim,
    norm_div, norm_mul, norm_gaussSum χ hχ ψ hψ, norm_gaussSum φ hφ ψ hψ,
    norm_gaussSum (χ * φ) hχφ ψ hψ]
  have hqpos : (0 : ℝ) < Real.sqrt (Fintype.card F) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Fintype.card_pos
  field_simp

end FormalDerivativeRiemann
