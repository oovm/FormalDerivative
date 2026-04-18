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

/-- 单位立方纤维至多 `3` 个元素（映入素域中 `X³ − x³` 的根集）。 -/
theorem fiber_cube_card_le (x : Fˣ) :
    (Finset.univ.filter (fun z : Fˣ => z ^ 3 = x ^ 3)).card ≤ 3 := by
  classical
  set S := Finset.univ.filter (fun z : Fˣ => z ^ 3 = x ^ 3) with hS
  have hcard : (S.image (fun z : Fˣ => (z : F))).card = S.card :=
    Finset.card_image_of_injective S (fun a b hab => Units.ext hab)
  rw [← hcard]
  have hsub : (S.image (fun z : Fˣ => (z : F)))
      ⊆ Finset.univ.filter
          (fun y : F => (X ^ 3 - C ((x : F) ^ 3) : F[X]).eval y = 0) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcast : ((z ^ 3 : Fˣ) : F) = ((x ^ 3 : Fˣ) : F) := by rw [hz.2]
    have hv : ((z : F)) ^ 3 = ((x : F)) ^ 3 := by simpa using hcast
    simp [hv]
  refine (Finset.card_le_card hsub).trans ?_
  have hdeg : (X ^ 3 - C ((x : F) ^ 3) : F[X]).natDegree ≤ 3 := by
    have h := Polynomial.natDegree_sub_le (X ^ 3 : F[X]) (C ((x : F) ^ 3))
    have h1 : (X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2 : (C ((x : F) ^ 3) : F[X]).natDegree = 0 := Polynomial.natDegree_C _
    omega
  have hne : (X ^ 3 - C ((x : F) ^ 3) : F[X]) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : F[X] => p.coeff 3) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hcoeff
    simp at hcoeff
  exact (rootCount_le_natDegree _ hne).trans hdeg

/-- 非立方元的平方也非立方：`g = (g/u)³`。 -/
theorem not_cube_sq {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g) :
    ¬∃ u : Fˣ, u ^ 3 = g ^ 2 := by
  rintro ⟨u, hu⟩
  apply hg
  refine ⟨g * u⁻¹, ?_⟩
  calc (g * u⁻¹) ^ 3 = g ^ 3 * (u ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
    _ = g ^ 3 * (g ^ 2)⁻¹ := by rw [hu]
    _ = g := by
        rw [show g ^ 3 = g * g ^ 2 from by rw [pow_succ']]
        rw [mul_inv_cancel_right]

end CubeClasses

end FormalDerivativeRiemann
