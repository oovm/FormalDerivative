import FormalDerivativeRiemann.KummerCubicCubeClasses

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三扭曲逐点纤维和（逻辑块 S8b-5c3）

`g` 非立方时，对任意 `d : F`：
`#{y : y³ = d} + #{y : y³ = g·d} + #{y : y³ = g²·d} = 3`。

* `d = 0`：三条曲线各恰有 `y = 0` 一个根；
* `d ≠ 0`：由 `cube_trichotomy` 恰有一个 `c ∈ {1,g,g²}` 使 `c·d` 为单位立方，
  该纤维恰有 `3` 点（`fiber_three_of_nonempty`），其余纤维为空。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section TwistFibers

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- 非空且 `w ≠ 0` 的立方纤维恰有 `3` 个元素。 -/
theorem fiber_three_of_nonempty {w : F} (hw : w ≠ 0) {u : F} (hu : u ^ 3 = w) :
    (Finset.univ.filter (fun y : F => y ^ 3 = w)).card = 3 := by
  classical
  have hcard0 : (Finset.univ.filter (fun y : F => y ^ 3 = (C w).eval 0)).card
      = (Finset.univ.filter (fun y : F => y ^ 3 = w)).card := by
    simp
  have hpos : 0 < (Finset.univ.filter (fun y : F => y ^ 3 = w)).card := by
    rw [Finset.card_pos]
    exact ⟨u, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hu⟩⟩
  rcases fiber_card (C w) 0 hω h3F with h | h | h
  · rw [← hcard0, h] at hpos
    exact absurd hpos (by omega)
  · have hw0 : (C w).eval 0 = 0 := fiber_card_eq_one_imp (D := C w) (x := 0) hω h3F h
    simp at hw0
    exact absurd hw0 hw
  · rw [hcard0] at h
    exact h

/-- 除法化归：`d = c₀·u³`、`y³ = c·d` ⇒ `(y/u)³ = c·c₀`。 -/
theorem cube_div_of_cube_mul {c c₀ u : Fˣ} {y d : F}
    (hdu : d = (c₀ : F) * (u : F) ^ 3) (hy : y ^ 3 = (c : F) * d) :
    (y / (u : F)) ^ 3 = ((c * c₀ : Fˣ) : F) := by
  have hu0 : (u : F) ≠ 0 := Units.ne_zero u
  rw [div_pow, hy, hdu, div_eq_mul_inv]
  rw [← mul_assoc (c : F) (c₀ : F) ((u : F) ^ 3),
    mul_assoc ((c : F) * (c₀ : F)) ((u : F) ^ 3) (((u : F) ^ 3)⁻¹),
    mul_inv_cancel₀ (pow_ne_zero 3 hu0), mul_one]
  push_cast
  ring

/-- 四阶立方根推出立方根：`g⁴` 是立方 ⇒ `g` 是立方。 -/
theorem cube_of_fourth {g : Fˣ} (h : ∃ z : Fˣ, z ^ 3 = g ^ 4) : ∃ u : Fˣ, u ^ 3 = g := by
  rcases h with ⟨z, hz⟩
  refine ⟨z / g, ?_⟩
  calc (z / g) ^ 3 = z ^ 3 / g ^ 3 := by rw [div_pow]
    _ = g ^ 4 / g ^ 3 := by rw [hz]
    _ = g := by
        rw [show (g : Fˣ) ^ 4 = g ^ 3 * g from by rw [pow_succ]]
        rw [mul_div_cancel_left]

/-- 空纤维引理：`d = c₀·u³`、`c·c₀` 非立方 ⇒ `#{y : y³ = c·d} = 0`。 -/
theorem fiber_eq_zero_twist {c c₀ u : Fˣ} {d : F}
    (hdu : d = (c₀ : F) * (u : F) ^ 3) (hbad : ¬∃ w : Fˣ, w ^ 3 = c * c₀) :
    (Finset.univ.filter (fun y : F => y ^ 3 = (c : F) * d)).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hy
  have hz3 := cube_div_of_cube_mul hω h3F (c := c) (c₀ := c₀) (u := u) hdu hy
  have hz0 : y / (u : F) ≠ 0 := by
    intro h0
    rw [h0] at hz3
    simp at hz3
  exact hbad ⟨Units.mk0 (y / (u : F)) hz0, by
    apply Units.ext
    show (y / (u : F)) ^ 3 = ((c * c₀ : Fˣ) : F)
    exact hz3⟩

/-- 非立方元的逆也非立方。 -/
theorem not_cube_inv {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g) :
    ¬∃ u : Fˣ, u ^ 3 = g⁻¹ := by
  rintro ⟨u, hu⟩
  apply hg
  exact ⟨u⁻¹, by rw [inv_pow, hu, inv_inv]⟩

/-- **三扭曲逐点纤维和**：`Σ_{c∈{1,g,g²}} #{y : y³ = c·d} = 3`。 -/
theorem fiber_twist_sum {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g) (d : F) :
    (Finset.univ.filter (fun y : F => y ^ 3 = d)).card
      + (Finset.univ.filter (fun y : F => y ^ 3 = (g : F) * d)).card
      + (Finset.univ.filter (fun y : F => y ^ 3 = ((g ^ 2 : Fˣ) : F) * d)).card = 3 := by
  classical
  by_cases hd : d = 0
  · subst hd
    have h0 : (Finset.univ.filter (fun y : F => y ^ 3 = (0 : F))).card = 1 := by
      have hset : (Finset.univ.filter (fun y : F => y ^ 3 = (0 : F))) = {0} := by
        ext y
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hy⟩
          exact eq_zero_of_pow_eq_zero hy
        · rintro rfl
          exact ⟨Finset.mem_univ _, by simp⟩
      rw [hset]
      simp
    rw [mul_zero ((g : Fˣ) : F), mul_zero (((g ^ 2 : Fˣ) : F)), h0]
  · set d' : Fˣ := Units.mk0 d hd with hd'
    have hd0 : d ≠ 0 := hd
    rcases cube_trichotomy hω h3F hg (d := d') with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · -- 情形 A：u³ = d'
      have hdu : d = (u : F) ^ 3 := by
        have h := congrArg (fun x : Fˣ => (x : F)) hu
        simpa [hd'] using h.symm
      have h1 : (Finset.univ.filter (fun y : F => y ^ 3 = d)).card = 3 :=
        fiber_three_of_nonempty hω h3F hd0 (u := (u : F)) hdu.symm
      have h2 : (Finset.univ.filter (fun y : F => y ^ 3 = (g : F) * d)).card = 0 :=
        fiber_eq_zero_twist hω h3F (c := g) (c₀ := 1) (u := u) (by
          rw [hdu]; push_cast; ring) (by simpa using hg)
      have h3 : (Finset.univ.filter
          (fun y : F => y ^ 3 = ((g ^ 2 : Fˣ) : F) * d)).card = 0 :=
        fiber_eq_zero_twist hω h3F (c := g ^ 2) (c₀ := 1) (u := u) (by
          rw [hdu]; push_cast; ring) (by simpa using not_cube_sq hω h3F hg)
      rw [h1, h2, h3]
    · -- 情形 B：u³ = g·d'，即 d = g⁻¹·u³；第二条纤维 3 点
      have hdu : d = ((g⁻¹ : Fˣ) : F) * (u : F) ^ 3 := by
        have hmu : ((g⁻¹ : Fˣ) : F) * (u : F) ^ 3 = d := by
          calc ((g⁻¹ : Fˣ) : F) * (u : F) ^ 3 = (((g⁻¹) * u ^ 3 : Fˣ) : F) := by
                push_cast; ring
            _ = ((g⁻¹ * (g * d') : Fˣ) : F) := by rw [hu]
            _ = ((d' : Fˣ) : F) := by
                rw [show (g⁻¹ * (g * d') : Fˣ) = d' from by group]
            _ = d := rfl
        exact hmu.symm
      have h2 : (Finset.univ.filter (fun y : F => y ^ 3 = (g : F) * d)).card = 3 := by
        refine fiber_three_of_nonempty hω h3F
          (w := (g : F) * d) (mul_ne_zero (Units.ne_zero g) hd0) (u := (u : F)) ?_
        calc (u : F) ^ 3 = ((u ^ 3 : Fˣ) : F) := (Units.val_pow_eq_pow_val u 3).symm
          _ = ((g * d' : Fˣ) : F) := by rw [hu]
          _ = (g : F) * d := by push_cast; rfl
      have h1 : (Finset.univ.filter (fun y : F => y ^ 3 = d)).card = 0 := by
        simpa using fiber_eq_zero_twist hω h3F (c := 1) (c₀ := g⁻¹) (u := u) hdu
          (by simpa using not_cube_inv hω h3F hg)
      have h3 : (Finset.univ.filter
          (fun y : F => y ^ 3 = ((g ^ 2 : Fˣ) : F) * d)).card = 0 :=
        fiber_eq_zero_twist hω h3F (c := g ^ 2) (c₀ := g⁻¹) (u := u) hdu (by
          simpa [show g ^ 2 * g⁻¹ = g from by group] using hg)
      rw [h1, h2, h3]
    · -- 情形 C：u³ = g²·d'，即 d = g⁻²·u³；第三条纤维 3 点
      have hdu : d = (((g⁻¹) ^ 2 : Fˣ) : F) * (u : F) ^ 3 := by
        have hmu : (((g⁻¹) ^ 2 : Fˣ) : F) * (u : F) ^ 3 = d := by
          calc (((g⁻¹) ^ 2 : Fˣ) : F) * (u : F) ^ 3
              = (((g⁻¹) ^ 2 * u ^ 3 : Fˣ) : F) := by push_cast; ring
            _ = (((g⁻¹) ^ 2 * (g ^ 2 * d') : Fˣ) : F) := by rw [hu]
            _ = ((d' : Fˣ) : F) := by
                rw [show ((g⁻¹) ^ 2 * (g ^ 2 * d') : Fˣ) = d' from by group]
            _ = d := rfl
        exact hmu.symm
      have h3 : (Finset.univ.filter
          (fun y : F => y ^ 3 = ((g ^ 2 : Fˣ) : F) * d)).card = 3 := by
        refine fiber_three_of_nonempty hω h3F
          (w := ((g ^ 2 : Fˣ) : F) * d) (mul_ne_zero (Units.ne_zero (g ^ 2)) hd0)
          (u := (u : F)) ?_
        calc (u : F) ^ 3 = ((u ^ 3 : Fˣ) : F) := (Units.val_pow_eq_pow_val u 3).symm
          _ = ((g ^ 2 * d' : Fˣ) : F) := by rw [hu]
          _ = ((g ^ 2 : Fˣ) : F) * d := by push_cast; rfl
      have h1 : (Finset.univ.filter (fun y : F => y ^ 3 = d)).card = 0 := by
        simpa using fiber_eq_zero_twist hω h3F (c := 1) (c₀ := (g⁻¹) ^ 2) (u := u) hdu
          (by simpa using not_cube_sq hω h3F (not_cube_inv hω h3F hg))
      have h2 : (Finset.univ.filter (fun y : F => y ^ 3 = (g : F) * d)).card = 0 := by
        simpa using fiber_eq_zero_twist hω h3F (c := g) (c₀ := (g⁻¹) ^ 2) (u := u) hdu
          (by simpa [show g * (g ^ 2)⁻¹ = g⁻¹ from by group] using not_cube_inv hω h3F hg)
      rw [h1, h2, h3]

end TwistFibers

end FormalDerivativeRiemann
