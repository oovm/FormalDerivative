import FormalDerivativeRiemann.DiagonalWeilBound

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = x⁴ − 1` 的射影点数界与存在性装配（逻辑块 F2-d）

射影模型 `Y³Z = X⁴ − Z⁴` 在 `Z = 0` 处只有 `(0 : 1 : 0)` 一个点，故

`N_proj = N_aff + 1`，

于是 F2-c4 的仿射界直接给出

`‖N_proj − (q + 1)‖ ≤ 6√q`（`g = 3` 的 Weil 界）。

再把 F2-c1 的 3 阶/4 阶特征存在性接上：`12 ∣ q − 1` 时该界**无条件**成立。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **射影点数界**：`‖N_proj − (q+1)‖ ≤ 6√q`。 -/
theorem diagonal_projective_bound {χ ψ : MulChar F ℂ} (hχ : orderOf χ = 3)
    (hψ : orderOf ψ = 4) :
    ‖(∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) + 1
        - ((Fintype.card F : ℂ) + 1)‖
      ≤ 6 * Real.sqrt (Fintype.card F) := by
  rw [show (∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) + 1
        - ((Fintype.card F : ℂ) + 1)
      = (∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) - (Fintype.card F : ℂ) by ring]
  exact diagonal_affine_bound hχ hψ

/-- **无条件射影点数界**：`12 ∣ q − 1` 时存在 3 阶与 4 阶特征，故界成立。 -/
theorem exists_diagonal_bound (h12 : 12 ∣ Fintype.card F - 1) :
    ∃ χ ψ : MulChar F ℂ, orderOf χ = 3 ∧ orderOf ψ = 4 ∧
      ‖(∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) + 1
          - ((Fintype.card F : ℂ) + 1)‖ ≤ 6 * Real.sqrt (Fintype.card F) := by
  have h3 : 3 ∣ Fintype.card F - 1 := (by norm_num : (3 : ℕ) ∣ 12).trans h12
  have h4 : 4 ∣ Fintype.card F - 1 := (by norm_num : (4 : ℕ) ∣ 12).trans h12
  obtain ⟨χ, hχ⟩ := exists_cubic_char h3
  obtain ⟨ψ, hψ⟩ := exists_quartic_char h4
  exact ⟨χ, ψ, hχ, hψ, diagonal_projective_bound hχ hψ⟩

end Diagonal
end FormalDerivativeRiemann
