import FormalDerivativeRiemann.KummerCubicCharSum
import FormalDerivativeRiemann.KummerCubicBombieriMainGenR

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三次特征和平方根界：一般参数 `(s,r)`（逻辑块 S36）

* `pointCount_twist_le_sqrt_gen_r`：S35 主上界在 `c·D` 上的形式；
* `cubicChar_sum_le_of_twist_bound`：**通用装配**——只要三条扭曲曲线
  `y³ = c·D(x)`（`c ∈ {1, g, g²}`）都有 `N_c ≤ q + C√q + D₀`，
  则 `‖Σ_x χ_ζ(D(x))‖ ≤ C√q + D₀`（与 `deg D` 无关）；
* `cubicChar_sum_le_sqrt_gen_r`：取 `C = 3dp^r+1`、`D₀ = d` 的实例。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section TwistBoundGenR

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- 扭曲曲线 `y³ = c·D(x)` 的单曲线上界（一般 `(s,r)`，`c ≠ 0`）。 -/
theorem pointCount_twist_le_sqrt_gen_r {D : F[X]} {d s r : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd : d % 3 ≠ 0) (hd2 : 2 ≤ d)
    (hr : 1 ≤ r) (hsr : r ≤ s)
    (h2dn : 2 * d + 2 ≤ p ^ s)
    (hcoll : d ^ 2 + 2 < p ^ (s - r) * (d * (p ^ r - 1) + 1))
    (h3j : 3 ∣ p ^ (s - r) - 1) (h3E : 3 ∣ p ^ (s + r) - 1)
    (hcard : Fintype.card F = p ^ (2 * s)) {c : F} (hc : c ≠ 0) :
    ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = c * D.eval pt.1)).card : ℝ)
      ≤ (Fintype.card F : ℝ)
        + (3 * d * p ^ r + 1) * Real.sqrt (Fintype.card F) + d := by
  have hdeg : (Polynomial.C c * D).natDegree = d := by
    rw [Polynomial.natDegree_C_mul hc, hD]
  have hmain := pointCount_le_sqrt_gen_r (D := Polynomial.C c * D) (s := s) (r := r) p
    hdeg hd hd2 hr hsr h2dn hcoll h3j h3E hcard hω h3F
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using hmain

/-- **通用特征和装配**：三扭曲曲线的单侧界 ⇒ 特征和界。 -/
theorem cubicChar_sum_le_of_twist_bound {D : F[X]} {Cst Dc : ℝ}
    (htwist : ∀ c : F, c ≠ 0 →
      ((Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = c * D.eval pt.1)).card : ℝ)
        ≤ (Fintype.card F : ℝ) + Cst * Real.sqrt (Fintype.card F) + Dc)
    {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g)
    (h : ℕ) (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1) :
    ‖∑ x : F, cubicChar h ((g ^ h : Fˣ) : F) omega3 (D.eval x)‖
      ≤ Cst * Real.sqrt (Fintype.card F) + Dc := by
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
  set M : ℝ := Cst * Real.sqrt (Fintype.card F) + Dc with hM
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
  have hU1 := htwist (1 : F) one_ne_zero
  have hUg := htwist (g : F) (Units.ne_zero g)
  have hUg2 := htwist ((g ^ 2 : Fˣ) : F) (Units.ne_zero (g ^ 2))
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

/-- **三次特征和平方根界（一般 `(s,r)`）**：`‖Σ_x χ(D(x))‖ ≤ (3dp^r+1)√q + d`。 -/
theorem cubicChar_sum_le_sqrt_gen_r {D : F[X]} {d s r : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd : d % 3 ≠ 0) (hd2 : 2 ≤ d)
    (hr : 1 ≤ r) (hsr : r ≤ s)
    (h2dn : 2 * d + 2 ≤ p ^ s)
    (hcoll : d ^ 2 + 2 < p ^ (s - r) * (d * (p ^ r - 1) + 1))
    (h3j : 3 ∣ p ^ (s - r) - 1) (h3E : 3 ∣ p ^ (s + r) - 1)
    (hcard : Fintype.card F = p ^ (2 * s))
    {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g)
    (h : ℕ) (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1) :
    ‖∑ x : F, cubicChar h ((g ^ h : Fˣ) : F) omega3 (D.eval x)‖
      ≤ (3 * d * p ^ r + 1) * Real.sqrt (Fintype.card F) + d :=
  cubicChar_sum_le_of_twist_bound hω h3F
    (fun c hc => pointCount_twist_le_sqrt_gen_r hω h3F (s := s) (r := r) p
      hD hd hd2 hr hsr h2dn hcoll h3j h3E hcard hc)
    hg h hh h3h

end TwistBoundGenR

end FormalDerivativeRiemann
