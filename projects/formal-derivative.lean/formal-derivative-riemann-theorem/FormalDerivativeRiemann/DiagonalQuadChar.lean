import FormalDerivativeRiemann.KummerFiberCount
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Complex.Basic

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 二次特征与平方纤维（逻辑块 F2-e1）

`q ≢ 1 (mod 4)` 时没有 4 阶特征，对角曲线 `y³ = x⁴ − 1` 的 Jacobi 展开要改用
二次特征。本块备料：

* `quadCharC`：mathlib 的 `quadraticChar : MulChar F ℤ` 沿 `ℤ → ℂ` 提升；
* `quadCharC_neg_one`：`−1` 非平方时取值 `−1`；
* `card_sq_eq`：`#{x : x² = c} = 1 + quadCharC c`（含 `c = 0`），
  由 G3a 的 `card_kummer_fiber`（`m = 2`）与 `quadraticChar` 的平方判定对接。

下一块（F2-e2）用它把 `#{x : x⁴ = y}` 算成 `1 + quadCharC y`，从而
`Σ_x χ(x⁴ − 1) = χ(−1)·J(χ, η)`，得到 `2√q` 界。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 二次特征（ℂ 值）：`quadraticChar` 沿 `ℤ → ℂ` 提升。 -/
noncomputable def quadCharC : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

/-- `quadCharC a = (quadraticChar F a : ℂ)`。 -/
theorem quadCharC_apply (a : F) :
    quadCharC (F := F) a = ((quadraticChar F a : ℤ) : ℂ) := by
  rw [quadCharC, MulChar.ringHomComp_apply]
  rfl

/-- `−1` 非平方时二次特征取 `−1`。 -/
theorem quadCharC_neg_one (h : ¬ IsSquare (-1 : F)) : quadCharC (F := F) (-1) = -1 := by
  rw [quadCharC_apply, quadraticChar_neg_one_iff_not_isSquare.mpr h]
  norm_num

/-- `−1` 非平方强制奇数特征（`(2 : F) ≠ 0`）。 -/
theorem two_ne_zero_of_not_isSquare_neg_one (h : ¬ IsSquare (-1 : F)) : (2 : F) ≠ 0 := by
  intro h2
  have h1 : (-1 : F) = 1 := by
    have h' : (1 : F) + 1 = 0 := by
      rw [← (show (2 : F) = 1 + 1 by norm_num)]
      exact h2
    calc (-1 : F) = (-1 : F) + 0 := (add_zero _).symm
      _ = (-1 : F) + (1 + 1) := by rw [h']
      _ = ((-1 : F) + 1) + 1 := by ring
      _ = 0 + 1 := by rw [neg_add_cancel]
      _ = 1 := zero_add 1
  exact h (by rw [h1]; exact ⟨1, by ring⟩)

/-- **平方纤维计数**：`#{x : x² = c} = 1 + quadCharC c`（`Odd (#F)` 时）。 -/
theorem card_sq_eq (hodd : Odd (Fintype.card F)) (c : F) :
    (Nat.card {x : F | x ^ 2 = c} : ℂ) = 1 + quadCharC (F := F) c := by
  classical
  have hdvd : 2 ∣ Fintype.card F - 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  rw [Kummer.card_kummer_fiber hdvd (by norm_num : (0 : ℕ) < 2) c]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [if_pos rfl, Nat.cast_one]
    have h0 : quadCharC (F := F) 0 = 0 := by
      rw [quadCharC_apply, quadraticChar_zero]
      norm_num
    rw [h0, add_zero]
  · rw [if_neg hc]
    have hiff : (∃ b : Fˣ, (b : F) ^ 2 = c) ↔ IsSquare c := by
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨(b : F), by rw [← hb]; ring⟩
      · rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := by
          rintro rfl
          exact hc (by rw [hr]; ring)
        exact ⟨Units.mk0 r hr0, by rw [Units.val_mk0, pow_two]; exact hr.symm⟩
    by_cases hsq : IsSquare c
    · rw [if_pos (hiff.mpr hsq)]
      have hq : quadraticChar F c = 1 := (quadraticChar_one_iff_isSquare hc).mpr hsq
      rw [quadCharC_apply, hq]
      norm_num
    · rw [if_neg (fun h => hsq (hiff.mp h))]
      have hq : quadraticChar F c = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
      rw [quadCharC_apply, hq]
      norm_num

end Diagonal
end FormalDerivativeRiemann
