import FormalDerivativeRiemann.KummerCubicPowBridge
import FormalDerivativeRiemann.StepanovCubicGeneral

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三次乘法特征与 `cubicChar` 的对齐（逻辑块 S9a）

任意非平凡三次复特征 `ψ : MulChar F ℂ`（逐点 `ψ a ^ 3 = 1`）满足
`ψ a = cubicChar h ((g^h : Fˣ) : F) omega3 a`（`∀ a`），其中 `g` 由
`ψ g = omega3` 选出：按立方类三分 `Fˣ = Cu ⊔ gCu ⊔ g²Cu` 逐支比较
（`ψ` 与 `cubicChar` 都在立方上取 `1`、在 `g` 上取 `omega3`）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `omega3³ = 1`。 -/
theorem omega3_cube : omega3 ^ 3 = 1 := by
  have h : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = 0 := by
    rw [omega3_sq_add, mul_zero]
  have e : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = omega3 ^ 3 - 1 := by ring
  rw [e, sub_eq_zero] at h
  exact h

/-- `omega3² ≠ 1`。 -/
theorem omega3_sq_ne_one : omega3 ^ 2 ≠ 1 := by
  intro h
  have hfac : (omega3 - 1) * (omega3 + 1) = 0 := by
    have e : (omega3 - 1) * (omega3 + 1) = omega3 ^ 2 - 1 := by ring
    rw [e, h, sub_self]
  rcases mul_eq_zero.mp hfac with h' | h'
  · exact omega3_ne_one (sub_eq_zero.mp h')
  · have hz : omega3 = -1 := by linear_combination h'
    have := omega3_sq_add
    rw [hz] at this
    norm_num at this

/-- 复三次单位根的三分法：`y³ = 1 ⇒ y ∈ {1, ω, ω²}`。 -/
theorem complex_cube_root_trichotomy {y : ℂ} (hy : y ^ 3 = 1) :
    y = 1 ∨ y = omega3 ∨ y = omega3 ^ 2 := by
  have hfac : (y - 1) * (y ^ 2 + y + 1) = 0 := by
    have h : (y - 1) * (y ^ 2 + y + 1) = y ^ 3 - 1 := by ring
    rw [h, hy, sub_self]
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · have hz : (y - omega3) * (y + omega3 + 1) = 0 := by
      have e : (y - omega3) * (y + omega3 + 1)
          = (y ^ 2 + y + 1) - (omega3 ^ 2 + omega3 + 1) := by ring
      rw [e, h, omega3_sq_add, sub_zero]
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · refine Or.inr (Or.inr ?_)
      have hy' : y = -omega3 - 1 := by linear_combination h1
      rw [hy']
      linear_combination -omega3_sq_add

section Align

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- **对齐**：非平凡三次复特征 `ψ` 等于 `cubicChar h (g^h) omega3`。 -/
theorem mulChar_eq_cubicChar {ψ : MulChar F ℂ} (hψ3 : ∀ a : F, a ≠ 0 → ψ a ^ 3 = 1)
    {g : Fˣ} (hg : ψ (g : F) = omega3)
    {h : ℕ} (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1) :
    ∀ a : F, ψ a = cubicChar h ((g ^ h : Fˣ) : F) omega3 a := by
  classical
  -- `g` 非立方（否则 `ψ g = 1`）
  have hgnc : ¬∃ u : Fˣ, u ^ 3 = g := by
    rintro ⟨u, hu⟩
    have hval : (g : F) = (u : F) ^ 3 := by
      rw [← hu, Units.val_pow_eq_pow_val]
    have h1 : ψ (g : F) = 1 := by
      rw [hval, map_pow, hψ3 (u : F) (Units.ne_zero u)]
    rw [h1] at hg
    exact omega3_ne_one hg.symm
  -- `ζ = g^h` 的基本性质
  set ζ : F := ((g ^ h : Fˣ) : F) with hζdef
  have hζ3 : ζ ^ 3 = 1 := by
    have hunit : (g ^ h : Fˣ) ^ 3 = 1 := by
      rw [← pow_mul]
      apply Units.ext
      show (((g : Fˣ) ^ (h * 3) : Fˣ) : F) = ((1 : Fˣ) : F)
      rw [Units.val_pow_eq_pow_val, show h * 3 = 3 * h by omega, h3h]
      simpa using FiniteField.pow_card_sub_one_eq_one (g : F) (Units.ne_zero g)
    have hcast := congrArg (fun u : Fˣ => (u : F)) hunit
    simpa [hζdef] using hcast
  have hζ0 : ζ ≠ 0 := by
    rw [hζdef]
    exact Units.ne_zero (g ^ h)
  have hζ1 : ζ ≠ 1 := by
    intro hcon
    have hunit : (g ^ h : Fˣ) = 1 := by
      apply Units.ext
      have hc : ((g ^ h : Fˣ) : F) = 1 := by
        simpa [hζdef] using hcon
      simpa using hc
    have hgh : ((g : F) ^ h) = 1 := by
      have hcast := congrArg (fun u : Fˣ => (u : F)) hunit
      simpa using hcast
    obtain ⟨z, hz⟩ :=
      (cube_iff_pow_eq_one hω h3F hgnc hh h3h (Units.ne_zero g)).mpr hgh
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at hz
      simp at hz
      exact (Units.ne_zero g) hz.symm
    apply hgnc
    exact ⟨Units.mk0 z hz0, by
      apply Units.ext
      show ((Units.mk0 z hz0 : Fˣ) ^ 3 : F) = (g : F)
      simpa [Units.val_mk0] using hz⟩
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
      have e : (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
      rw [e, hζ3, sub_self]
    rcases mul_eq_zero.mp hfac with h' | h'
    · exact absurd (sub_eq_zero.mp h') hζ1
    · exact h'
  -- 逐点比较
  intro a
  by_cases ha : a = 0
  · subst ha
    rw [MulChar.map_zero]
    have h0ζ : (0 : F) ≠ ζ := Ne.symm hζ0
    have h0ζ2 : (0 : F) ≠ ζ ^ 2 := Ne.symm (pow_ne_zero 2 hζ0)
    simp [cubicChar, zero_pow hh.ne', h0ζ, h0ζ2]
  · set u : Fˣ := Units.mk0 a ha with hu
    have hcover := cubes_cover hω h3F hgnc
    have hmem : u ∈ Finset.univ.image (fun z : Fˣ => z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3)
        ∪ Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3) := by
      rw [← hcover]
      exact Finset.mem_univ u
    rcases Finset.mem_union.mp hmem with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · -- 情形 1：`a = c³`
        obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h1
        have hval : (a : F) = (c : F) ^ 3 := by
          have h := congrArg (fun u : Fˣ => (u : F)) hc
          rw [hu] at h
          simpa [Units.val_pow_eq_pow_val] using h.symm
        have hψ : ψ a = 1 := by
          rw [hval, map_pow, hψ3 (c : F) (Units.ne_zero c)]
        have hone : ((c : Fˣ) ^ 3) ^ h = 1 := by
          rw [← pow_mul]
          apply Units.ext
          show (((c : Fˣ) ^ (3 * h) : Fˣ) : F) = ((1 : Fˣ) : F)
          rw [Units.val_pow_eq_pow_val, h3h]
          simpa using FiniteField.pow_card_sub_one_eq_one (c : F) (Units.ne_zero c)
        have hunit : u ^ h = 1 := by
          rw [← hc, hone]
        have hpow : a ^ h = 1 := by
          have hcast : ((u ^ h : Fˣ) : F) = a ^ h := by
            rw [hu, Units.val_pow_eq_pow_val, Units.val_mk0]
          rw [← hcast, hunit]
          rfl
        rw [hψ, cubicChar, hpow]
        have h1ζ : (1 : F) ≠ ζ := fun h' => hζ1 h'.symm
        have h1ζ2 : (1 : F) ≠ ζ ^ 2 := fun h' => zeta_sq_ne_one hζ hζ1 h'.symm
        simp [h1ζ, h1ζ2]
      · -- 情形 2：`a = g·c³`
        obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h2
        have hval : (a : F) = (g : F) * (c : F) ^ 3 := by
          have h := congrArg (fun u : Fˣ => (u : F)) hc
          rw [hu] at h
          simpa [Units.val_mul, Units.val_pow_eq_pow_val] using h.symm
        have hψ : ψ a = omega3 := by
          rw [hval, map_mul, map_pow, hg, hψ3 (c : F) (Units.ne_zero c)]
          ring
        have hone : ((c : Fˣ) ^ 3) ^ h = 1 := by
          rw [← pow_mul]
          apply Units.ext
          show (((c : Fˣ) ^ (3 * h) : Fˣ) : F) = ((1 : Fˣ) : F)
          rw [Units.val_pow_eq_pow_val, h3h]
          simpa using FiniteField.pow_card_sub_one_eq_one (c : F) (Units.ne_zero c)
        have hunit : u ^ h = g ^ h := by
          rw [← hc, mul_pow, hone, mul_one]
        have hpow : a ^ h = ζ := by
          have hcast : ((u ^ h : Fˣ) : F) = a ^ h := by
            rw [hu, Units.val_pow_eq_pow_val, Units.val_mk0]
          rw [← hcast, hunit]
        rw [hψ, cubicChar, hpow]
        have hζζ2 : ζ ≠ ζ ^ 2 := fun h' => zeta_sq_ne_self hζ hζ1 h'.symm
        simp [hζ1, hζζ2]
    · -- 情形 3：`a = g²·c³`
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h3
      have hval : (a : F) = (g : F) ^ 2 * (c : F) ^ 3 := by
        have h := congrArg (fun u : Fˣ => (u : F)) hc
        rw [hu] at h
        simpa [Units.val_mul, Units.val_pow_eq_pow_val] using h.symm
      have hψ : ψ a = omega3 ^ 2 := by
        rw [hval, map_mul, map_pow, map_pow, hg, hψ3 (c : F) (Units.ne_zero c)]
        ring
      have hone : ((c : Fˣ) ^ 3) ^ h = 1 := by
        rw [← pow_mul]
        apply Units.ext
        show (((c : Fˣ) ^ (3 * h) : Fˣ) : F) = ((1 : Fˣ) : F)
        rw [Units.val_pow_eq_pow_val, h3h]
        simpa using FiniteField.pow_card_sub_one_eq_one (c : F) (Units.ne_zero c)
      have hunit : u ^ h = (g ^ 2 : Fˣ) ^ h := by
        rw [← hc, mul_pow, hone, mul_one]
      have hsq : (((g ^ 2 : Fˣ) ^ h : Fˣ) : F) = ζ ^ 2 := by
        rw [hζdef]
        have h2 : (g ^ 2 : Fˣ) ^ h = ((g : Fˣ) ^ h) ^ 2 := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          omega
        rw [h2, Units.val_pow_eq_pow_val]
      have hpow : a ^ h = ζ ^ 2 := by
        have hcast : ((u ^ h : Fˣ) : F) = a ^ h := by
          rw [hu, Units.val_pow_eq_pow_val, Units.val_mk0]
        rw [← hcast, hunit, hsq]
      rw [hψ, cubicChar, hpow]
      have hζ2_1 : ζ ^ 2 ≠ 1 := zeta_sq_ne_one hζ hζ1
      have hζζ2 : ζ ^ 2 ≠ ζ := zeta_sq_ne_self hζ hζ1
      simp [hζ2_1, hζζ2]

end Align

end FormalDerivativeRiemann
