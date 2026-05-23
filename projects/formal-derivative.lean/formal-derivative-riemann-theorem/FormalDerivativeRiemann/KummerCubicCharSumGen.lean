import FormalDerivativeRiemann.KummerCubicCharSum
import FormalDerivativeRiemann.KummerCubicTwistBoundGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三次特征和的平方根界：任意次数（逻辑块 S31）

把 S8c-2 的 `cubicChar_sum_le_sqrt` 从 `deg D = 4` 推广到任意 `deg D = d`
（`3 ∤ d`、`2 ≤ d ≤ p`）：

`D` 首一、`#F = p^{6k}`、`p ≡ 1 (mod 3)`、`g` 非立方、`3h = q − 1` 时

`‖Σ_x χ_ζ(D(x))‖ ≤ (2dp+p+1)√q + d`，其中 `ζ = g^h`。

装配链与 `d = 4` 相同：三扭曲曲线上界（S30）→ 桥 `curve_twist_card_eq`
→ 三个根计数界 → 三次 Stepanov 归约 `abs_cubicChar_sum_le_of_rootCount`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section CharSumGen

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- **三次特征和平方根界（任意 `d`）**：`‖Σ_x χ(D(x))‖ ≤ (2dp+p+1)√q + d`。 -/
theorem cubicChar_sum_le_sqrt_gen {D : F[X]} {d : ℕ}
    (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd : d % 3 ≠ 0) (hd2 : 2 ≤ d) (hdp : d ≤ p)
    (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k))
    {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g)
    (h : ℕ) (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1) :
    ‖∑ x : F, cubicChar h ((g ^ h : Fˣ) : F) omega3 (D.eval x)‖
      ≤ (2 * d * p + p + 1) * Real.sqrt (Fintype.card F) + d := by
  classical
  set ζ : F := ((g ^ h : Fˣ) : F) with hζdef
  -- `g` 的 `h` 次幂是三次单位根
  have hg3h : (g : Fˣ) ^ (3 * h) = 1 := by
    apply Units.ext
    show (((g : Fˣ) ^ (3 * h) : Fˣ) : F) = ((1 : Fˣ) : F)
    rw [Units.val_pow_eq_pow_val, h3h]
    simpa using FiniteField.pow_card_sub_one_eq_one (g : F) (Units.ne_zero g)
  have hζ3 : ζ ^ 3 = 1 := by
    have hunit : (g ^ h : Fˣ) ^ 3 = 1 := by
      rw [← pow_mul, show h * 3 = 3 * h by omega, hg3h]
    have hcast := congrArg (fun u : Fˣ => (u : F)) hunit
    simpa [hζdef] using hcast
  have hζ1 : ζ ≠ 1 := by
    intro hcon
    have hunit : (g ^ h : Fˣ) = 1 := by
      apply Units.ext
      have hcast : ((g ^ h : Fˣ) : F) = 1 := by
        rw [← hζdef]
        exact hcon
      simpa using hcast
    have hgh : ((g : F) ^ h) = 1 := by
      have hcast := congrArg (fun u : Fˣ => (u : F)) hunit
      simpa using hcast
    obtain ⟨z, hz⟩ :=
      (cube_iff_pow_eq_one hω h3F hg hh h3h (Units.ne_zero g)).mpr hgh
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at hz
      simp at hz
      exact (Units.ne_zero g) hz.symm
    apply hg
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
  -- 常数与 `C₀`
  set M : ℝ := (2 * d * p + p + 1) * Real.sqrt (Fintype.card F) + d with hM
  have hsqrtpos : 0 < Real.sqrt (Fintype.card F : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Fintype.card_pos
  have hsqrt_ne : Real.sqrt (Fintype.card F) ≠ 0 := ne_of_gt hsqrtpos
  set C₀ : ℝ := M / (3 * Real.sqrt (Fintype.card F)) with hC₀
  have hC₀val : 3 * C₀ * Real.sqrt (Fintype.card F) = M := by
    rw [hC₀]
    field_simp
  have hM3 : M / 3 = C₀ * Real.sqrt (Fintype.card F) := by
    rw [← hC₀val]
    ring
  -- 扭曲曲线上的单侧界
  have hU1 := pointCount_twist_le_sqrt_gen hω h3F p k hD hd hd2 hdp hp1 hk hcard
    (c := (1 : F)) one_ne_zero
  have hUg := pointCount_twist_le_sqrt_gen hω h3F p k hD hd hd2 hdp hp1 hk hcard
    (c := (g : F)) (Units.ne_zero g)
  have hUg2 := pointCount_twist_le_sqrt_gen hω h3F p k hD hd hd2 hdp hp1 hk hcard
    (c := ((g ^ 2 : Fˣ) : F)) (Units.ne_zero (g ^ 2))
  -- 桥：曲线点数 = 3·根计数 + 零点数
  have hB1 := curve_twist_card_eq hω h3F hg hh h3h (D := D)
    (c := (1 : F)) one_ne_zero
  have hBg := curve_twist_card_eq hω h3F hg hh h3h (D := D)
    (c := (g : F)) (Units.ne_zero g)
  have hBg2 := curve_twist_card_eq hω h3F hg hh h3h (D := D)
    (c := ((g ^ 2 : Fˣ) : F)) (Units.ne_zero (g ^ 2))
  have hB1' : (Finset.univ.filter
        (fun pt : F × F => pt.2 ^ 3 = (1 : F) * D.eval pt.1)).card
      = 3 * rootCount F (D ^ h - C (1 : F)) + rootCount F D := by
    simpa using hB1
  -- `((g²)^h)⁻¹ = ζ`
  have hcast_g2 : ((((g ^ 2 : Fˣ) : F) ^ h)⁻¹) = ζ := by
    have hunit : ((g ^ 2 : Fˣ) ^ h)⁻¹ = (g : Fˣ) ^ h := by
      have hx3 : ((g : Fˣ) ^ h) ^ 3 = 1 := by
        rw [← pow_mul, show h * 3 = 3 * h by omega, hg3h]
      have h2 : (g ^ 2 : Fˣ) ^ h = ((g : Fˣ) ^ h) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        omega
      rw [h2]
      calc (((g : Fˣ) ^ h) ^ 2)⁻¹ = (((g : Fˣ) ^ h) ^ 2)⁻¹ * 1 := (mul_one _).symm
        _ = (((g : Fˣ) ^ h) ^ 2)⁻¹ * ((g : Fˣ) ^ h) ^ 3 := by rw [hx3]
        _ = (g : Fˣ) ^ h := by group
    have hcast := congrArg (fun u : Fˣ => (u : F)) hunit
    simpa [hζdef] using hcast
  -- `((g)^h)⁻¹ = ζ²`
  have hcast_g : ((((g : Fˣ) : F) ^ h)⁻¹) = ζ ^ 2 := by
    have hunit : ((g : Fˣ) ^ h)⁻¹ = (g ^ 2 : Fˣ) ^ h := by
      have hx3 : ((g : Fˣ) ^ h) ^ 3 = 1 := by
        rw [← pow_mul, show h * 3 = 3 * h by omega, hg3h]
      have h2 : (g ^ 2 : Fˣ) ^ h = ((g : Fˣ) ^ h) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        omega
      rw [h2]
      calc ((g : Fˣ) ^ h)⁻¹ = ((g : Fˣ) ^ h)⁻¹ * 1 := (mul_one _).symm
        _ = ((g : Fˣ) ^ h)⁻¹ * ((g : Fˣ) ^ h) ^ 3 := by rw [hx3]
        _ = ((g : Fˣ) ^ h) ^ 2 := by group
    have hζsq : ζ ^ 2 = (((g ^ 2 : Fˣ) : F) ^ h) := by
      rw [hζdef]
      have hunit : ((g ^ h : Fˣ)) ^ 2 = (g ^ 2 : Fˣ) ^ h := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        omega
      have hcast := congrArg (fun u : Fˣ => (u : F)) hunit
      simpa using hcast
    rw [hζsq]
    simpa using congrArg (fun u : Fˣ => (u : F)) hunit
  -- 三个根计数界
  have hA : (rootCount F (D ^ h - C (1 : F)) : ℝ)
      ≤ ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3
        + C₀ * Real.sqrt (Fintype.card F) := by
    have hNB : ((Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = (1 : F) * D.eval pt.1)).card : ℝ)
        ≤ (Fintype.card F : ℝ) + M := by
      simpa [hM, add_assoc] using hU1
    have hbridgeR : ((Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = (1 : F) * D.eval pt.1)).card : ℝ)
        = 3 * (rootCount F (D ^ h - C (1 : F)) : ℝ) + (rootCount F D : ℝ) := by
      rw [hB1']
      push_cast
      ring
    have h3A : 3 * (rootCount F (D ^ h - C (1 : F)) : ℝ) + (rootCount F D : ℝ)
        ≤ (Fintype.card F : ℝ) + M := by
      rw [← hbridgeR]
      exact hNB
    have hmid : (rootCount F (D ^ h - C (1 : F)) : ℝ)
        ≤ ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3 + M / 3 := by
      linarith
    calc (rootCount F (D ^ h - C (1 : F)) : ℝ)
        ≤ ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3 + M / 3 := hmid
      _ = ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3
            + C₀ * Real.sqrt (Fintype.card F) := by rw [hM3]
  have hB : (rootCount F (D ^ h - C ζ) : ℝ)
      ≤ ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3
        + C₀ * Real.sqrt (Fintype.card F) := by
    have hNB : ((Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = ((g ^ 2 : Fˣ) : F) * D.eval pt.1)).card : ℝ)
        ≤ (Fintype.card F : ℝ) + M := by
      simpa [hM, add_assoc] using hUg2
    have hbridgeN : (Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = ((g ^ 2 : Fˣ) : F) * D.eval pt.1)).card
        = 3 * rootCount F (D ^ h - C ζ) + rootCount F D := by
      rw [hBg2, hcast_g2]
    have hbridgeR : ((Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = ((g ^ 2 : Fˣ) : F) * D.eval pt.1)).card : ℝ)
        = 3 * (rootCount F (D ^ h - C ζ) : ℝ) + (rootCount F D : ℝ) := by
      rw [hbridgeN]
      push_cast
      ring
    have h3A : 3 * (rootCount F (D ^ h - C ζ) : ℝ) + (rootCount F D : ℝ)
        ≤ (Fintype.card F : ℝ) + M := by
      rw [← hbridgeR]
      exact hNB
    have hmid : (rootCount F (D ^ h - C ζ) : ℝ)
        ≤ ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3 + M / 3 := by
      linarith
    calc (rootCount F (D ^ h - C ζ) : ℝ)
        ≤ ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3 + M / 3 := hmid
      _ = ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3
            + C₀ * Real.sqrt (Fintype.card F) := by rw [hM3]
  have hC : (rootCount F (D ^ h - C (ζ ^ 2)) : ℝ)
      ≤ ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3
        + C₀ * Real.sqrt (Fintype.card F) := by
    have hNB : ((Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = (g : F) * D.eval pt.1)).card : ℝ)
        ≤ (Fintype.card F : ℝ) + M := by
      simpa [hM, add_assoc] using hUg
    have hbridgeN : (Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = (g : F) * D.eval pt.1)).card
        = 3 * rootCount F (D ^ h - C (ζ ^ 2)) + rootCount F D := by
      rw [hBg, hcast_g]
    have hbridgeR : ((Finset.univ.filter
          (fun pt : F × F => pt.2 ^ 3 = (g : F) * D.eval pt.1)).card : ℝ)
        = 3 * (rootCount F (D ^ h - C (ζ ^ 2)) : ℝ) + (rootCount F D : ℝ) := by
      rw [hbridgeN]
      push_cast
      ring
    have h3A : 3 * (rootCount F (D ^ h - C (ζ ^ 2)) : ℝ) + (rootCount F D : ℝ)
        ≤ (Fintype.card F : ℝ) + M := by
      rw [← hbridgeR]
      exact hNB
    have hmid : (rootCount F (D ^ h - C (ζ ^ 2)) : ℝ)
        ≤ ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3 + M / 3 := by
      linarith
    calc (rootCount F (D ^ h - C (ζ ^ 2)) : ℝ)
        ≤ ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3 + M / 3 := hmid
      _ = ((Fintype.card F : ℝ) - (rootCount F D : ℝ)) / 3
            + C₀ * Real.sqrt (Fintype.card F) := by rw [hM3]
  -- 三次 Stepanov 归约
  have hmain := abs_cubicChar_sum_le_of_rootCount (F := F) h hh h3h hζ hζ1 D hA hB hC
  calc ‖∑ x : F, cubicChar h ζ omega3 (D.eval x)‖
      ≤ 3 * C₀ * Real.sqrt (Fintype.card F) := hmain
    _ = M := hC₀val

end CharSumGen

end FormalDerivativeRiemann
