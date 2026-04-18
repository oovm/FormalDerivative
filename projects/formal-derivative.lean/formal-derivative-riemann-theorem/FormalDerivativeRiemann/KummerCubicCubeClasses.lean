import FormalDerivativeRiemann.KummerCubicTwistSum

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 立方类基础（逻辑块 S8b-5c2a）

* `omega_ne_zero`：`ω ≠ 0`；
* `omega_pairwise`：`1, u, u²`（`u = mk0 ω`）互异。

后续逻辑块将用它们建立"三扭曲集合互斥且覆盖 `Fˣ`"。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section CubeClasses

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- `ω ≠ 0`。 -/
theorem omega_ne_zero : ω ≠ 0 := by
  intro h
  have h3 := omega_cube hω
  rw [h] at h3
  simp at h3

/-- `1, u, u²`（`u = mk0 ω`）互异。 -/
theorem omega_pairwise :
    (1 : Fˣ) ≠ Units.mk0 ω (omega_ne_zero hω h3F) ∧
      (1 : Fˣ) ≠ (Units.mk0 ω (omega_ne_zero hω h3F)) ^ 2 ∧
      Units.mk0 ω (omega_ne_zero hω h3F)
        ≠ (Units.mk0 ω (omega_ne_zero hω h3F)) ^ 2 := by
  classical
  set u : Fˣ := Units.mk0 ω (omega_ne_zero hω h3F) with hu
  have hu1 : u ≠ 1 := by
    intro h
    apply omega_ne_one hω h3F
    have h1 : (u : F) = 1 := by rw [h]; rfl
    simpa [hu] using h1
  have hu2 : u ^ 2 ≠ 1 := by
    intro h
    apply omega_sq_ne_one hω h3F
    have hcast : ((u ^ 2 : Fˣ) : F) = ((1 : Fˣ) : F) := by rw [h]
    have hsq : (u : F) ^ 2 = 1 := by simpa using hcast
    simpa [hu] using hsq
  have hu12 : u ≠ u ^ 2 := by
    intro h
    have h2 : u * 1 = u * u := by
      calc u * 1 = u := mul_one u
        _ = u ^ 2 := h
        _ = u * u := by rw [pow_two]
    have h1 : (1 : Fˣ) = u := mul_left_cancel h2
    exact hu1 h1.symm
  exact ⟨hu1.symm, fun h => hu2 h.symm, hu12⟩

end CubeClasses

end FormalDerivativeRiemann
