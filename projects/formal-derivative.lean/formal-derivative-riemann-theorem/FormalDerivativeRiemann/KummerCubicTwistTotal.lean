import FormalDerivativeRiemann.KummerCubicFiberSum

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三扭曲点计数总和（逻辑块 S8b-5c3b）

* `pointCount_twist_eq_sum`：把 `#{(x,y) : y³ = c·D(x)}` 按 `x` 纤维分解为
  `Σ_x #{y : y³ = c·D(x)}`；
* `sum_pointCount_twists`：`g` 非立方时
  `N_1 + N_g + N_{g²} = 3q`（逐点 `fiber_twist_sum` 后对 `x` 求和）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section PointTwistSum

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- 点计数按 `x` 纤维分解：`#{(x,y) : y³ = c·D(x)} = Σ_x #{y : y³ = c·D(x)}`。 -/
theorem pointCount_twist_eq_sum (D : F[X]) (c : F) :
    (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = c * D.eval pt.1)).card
      = ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = c * D.eval x)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = c * D.eval pt.1))
    (f := fun pt : F × F => pt.1) (t := Finset.univ)
    (fun a _ => by simp)]
  refine Finset.sum_congr rfl ?_
  intro x _
  have himg : (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = c * D.eval pt.1)).filter
        (fun pt => pt.1 = x)
      = (Finset.univ.filter (fun y : F => y ^ 3 = c * D.eval x)).image
          (fun y => (x, y)) := by
    ext pt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hpt, hp⟩
      refine ⟨pt.2, ?_, ?_⟩
      · rw [← hp]
        exact hpt
      · rw [← hp]
    · rintro ⟨y, hy, rfl⟩
      simp [hy]
  rw [himg]
  exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)

/-- **三扭曲点计数总和**：`N_1 + N_g + N_{g²} = 3q`。 -/
theorem sum_pointCount_twists (D : F[X]) {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g) :
    (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card
      + (Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = (g : F) * D.eval pt.1)).card
      + (Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = ((g ^ 2 : Fˣ) : F) * D.eval pt.1)).card
      = 3 * Fintype.card F := by
  classical
  have h1 : (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = D.eval pt.1)).card
      = ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = D.eval x)).card := by
    simpa using pointCount_twist_eq_sum hω h3F D (1 : F)
  have hg1 := pointCount_twist_eq_sum hω h3F D (g : F)
  have hg2 := pointCount_twist_eq_sum hω h3F D (((g ^ 2 : Fˣ) : F))
  rw [h1, hg1, hg2]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hstep : (∑ x : F, ((Finset.univ.filter
        (fun y : F => y ^ 3 = D.eval x)).card
      + (Finset.univ.filter (fun y : F => y ^ 3 = (g : F) * D.eval x)).card
      + (Finset.univ.filter
          (fun y : F => y ^ 3 = ((g ^ 2 : Fˣ) : F) * D.eval x)).card))
      = ∑ _x : F, 3 := by
    refine Finset.sum_congr rfl ?_
    intro x _
    simpa using fiber_twist_sum hω h3F hg (D.eval x)
  rw [hstep, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end PointTwistSum

end FormalDerivativeRiemann
