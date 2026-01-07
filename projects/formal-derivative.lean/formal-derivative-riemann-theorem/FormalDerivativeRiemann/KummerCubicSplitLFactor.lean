import FormalDerivativeRiemann.KummerCubicSplitOrbit

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `r = 3`、`m = 3` 的仿射 L 因子（逻辑块 S5c-1）

对 `D = ∏_{a∈s}(X−a)`、`#s = 3`、`φ³ = 1`，定义仿射 L 多项式
`L_A(u) = A_0 + A_1u + A_2u²`。S5b-2 给出 `A_0+A_1+A_2=0`，S4 给出
`‖1+A_1‖ = √q`。本文件把两者组装成

`L_A(u) = (1−u)(1+(1+A_1)u)`，

于是 `L_A` 的复根只有 `u = 1`（∞ 因子伪根）与 `u = −1/(1+A_1)`（临界根，
`‖u‖² = q⁻¹`）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- Finset 形式的 S4 模长：`‖1 + A_1‖ = √q`。 -/
theorem norm_one_add_AQ_one_split_cubic_finset {s : Finset k} (hs : s.card = 3)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1) :
    ‖1 + AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 1‖ = Real.sqrt (Fintype.card k) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  have hD : (∏ x ∈ ({a, b, c} : Finset k), (X - C x))
      = (X - C a) * (X - C b) * (X - C c) := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]
    ring
  rw [hD]
  exact norm_one_add_AQ_one_split_cubic hab hac hbc φ hφ1 hφ3

/-- 仿射 L 多项式 `A_0 + A_1u + A_2u²`。 -/
noncomputable def LaffSplit (s : Finset k) (φ : MulChar kˣ ℂ) : ℂ[X] :=
  C (AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 0)
    + C (AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 1) * X
    + C (AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 2) * X ^ 2

/-- **仿射 L 因子分解**：`L_A(u) = (1−u)(1+(1+A_1)u)`。 -/
theorem LaffSplit_factor {s : Finset k} (hs : s.card = 3)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1) :
    LaffSplit s φ
      = (1 - X) * (1 + C (1 + AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 1) * X) := by
  have h0 : AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 0 = 1 :=
    AQ_zero _ (kummerRes_one φ _)
  have hsum := AQ_zero_add_one_add_two_split hs φ hφ1 hφ3
  have h2' : AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 1
      + AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 2 = -1 := by
    have := hsum
    rw [h0] at this
    linear_combination this
  have h2 : AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 2
      = -(1 + AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 1) := by
    linear_combination h2'
  rw [LaffSplit, h0, h2]
  simp only [Polynomial.C_add, Polynomial.C_neg, Polynomial.C_1]
  ring

/-- **仿射 L 多项式的根**：要么是 ∞ 伪根 `u=1`，要么在临界圆 `‖u‖²=q⁻¹`。 -/
theorem LaffSplit_root {s : Finset k} (hs : s.card = 3)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1)
    {u : ℂ} (hu : (LaffSplit s φ).eval u = 0) :
    u = 1 ∨ ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  rw [LaffSplit_factor hs φ hφ1 hφ3] at hu
  simp only [eval_mul, eval_sub, eval_one, eval_X, eval_add, eval_C] at hu
  rcases mul_eq_zero.mp hu with h | h
  · left
    linear_combination -h
  · right
    have h1 : 1 + (1 + AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 1) * u = 0 := by
      linear_combination h
    have hnorm := norm_one_add_AQ_one_split_cubic_finset hs φ hφ1 hφ3
    have hA1 : (1 + AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 1) ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hnorm
      have hqpos : 0 < Real.sqrt (Fintype.card k) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
      linarith
    have hu_eq : u = -1 / (1 + AQ (kummerRes φ (∏ a ∈ s, (X - C a))) 1) := by
      field_simp [hA1]
      linear_combination h1
    rw [hu_eq, norm_div, norm_neg, norm_one, hnorm]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]

end Kummer
end FormalDerivativeRiemann
