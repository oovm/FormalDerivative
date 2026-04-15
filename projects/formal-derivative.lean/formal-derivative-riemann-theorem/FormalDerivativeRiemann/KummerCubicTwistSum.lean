import FormalDerivativeRiemann.KummerCubicBombieriMain

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三次扭曲的准备：`3 ∣ #F − 1` 与立方类（逻辑块 S8b-5c1）

* `three_dvd_card_sub_one`：本原三次单位根存在且 `char ≠ 3` ⇒ `3 ∣ #F − 1`；
* `cube_iff_three_dvd`：对 `Fˣ` 的生成元 `γ`（阶 `#F − 1`），
  `γ^k` 是立方数当且仅当 `3 ∣ k`。

这些是"三扭曲曲线点数和 = 3q"的群论基础。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 本原三次单位根存在且 `char ≠ 3` ⇒ `3 ∣ #F − 1`。 -/
theorem three_dvd_card_sub_one {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0) :
    3 ∣ Fintype.card F - 1 := by
  have hω3 : ω ^ 3 = 1 := omega_cube hω
  have hω1 : ω ≠ 1 := omega_ne_one hω h3F
  have hω2 : ω ^ 2 ≠ 1 := omega_sq_ne_one hω h3F
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h] at hω3
    norm_num at hω3
  set u : Fˣ := Units.mk0 ω hω0 with hu
  have hu3 : u ^ 3 = 1 := by
    apply Units.ext
    show (u : F) ^ 3 = 1
    simpa [hu] using hω3
  have hu1 : u ≠ 1 := by
    intro h
    apply hω1
    have : (u : F) = 1 := by rw [h]; rfl
    simpa [hu] using this
  have hu2 : u ^ 2 ≠ 1 := by
    intro h
    apply hω2
    have hcast : ((u ^ 2 : Fˣ) : F) = ((1 : Fˣ) : F) := by rw [h]
    have hsq : (u : F) ^ 2 = 1 := by simpa using hcast
    simpa [hu] using hsq
  have hord : orderOf u = 3 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 3)]
    refine ⟨hu3, ?_⟩
    intro m hm hm3
    interval_cases m
    · simpa using hu1
    · exact hu2
  have hdvd : orderOf u ∣ Fintype.card Fˣ := orderOf_dvd_card (x := u)
  rw [hord, Fintype.card_units] at hdvd
  exact hdvd

end FormalDerivativeRiemann
