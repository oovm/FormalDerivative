import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import FormalDerivativeParity.Problems.PolynomialQuadratic

/-!
# 二次固定和模型：不可约对的精确计数

取奇特征有限域 `F`、固定 `h : F`、`h ≠ 0`，考察固定和分解

    F_a = T ^ 2 - a,   G_a = T ^ 2 - (h - a),   F_a + G_a = 2 T ^ 2 - h.

`a ≠ 0, h` 时 `T ^ 2 - a` 不可约当且仅当 `a` 非平方，所以“两端都不可约”的
指示量与二次特征投影 `(1 - χ a) (1 - χ (h - a)) / 4` 一致。沿固定和把指示量
求和，再用 Jacobi 和的移位恒等式 `∑ a, χ a χ (h - a) = -χ (-1)`，即得精确个数

    #{(F_a, G_a) 两端都不可约} = (q - 2 + 2 χ h - χ (-1)) / 4.

本模块形式化这条链的代数核心：特征移位和、`T ^ 2 - a` 的不可约判据，以及
上面的投影恒等式。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 固定和下二次特征的相关和：`∑ a, χ a * χ (h - a) = -χ (-1)`（`h ≠ 0`）。 -/
theorem quadraticChar_twisted_sum (hF : ringChar F ≠ 2) {h : F} (hh : h ≠ 0) :
    ∑ a : F, quadraticChar F a * quadraticChar F (h - a) = -quadraticChar F (-1) := by
  have hinv : (quadraticChar F)⁻¹ = quadraticChar F :=
    (quadraticChar_isQuadratic (F := F)).inv
  have hsub : (∑ a : F, quadraticChar F a * quadraticChar F (h - a))
      = ∑ t : F, quadraticChar F t * quadraticChar F (1 - t) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ h hh)
      (fun a => quadraticChar F a * quadraticChar F (h - a))]
    apply Finset.sum_congr rfl
    intro t _
    change quadraticChar F (h * t) * quadraticChar F (h - h * t)
      = quadraticChar F t * quadraticChar F (1 - t)
    have hh2 : quadraticChar F h * quadraticChar F h = 1 := by
      rw [← pow_two, quadraticChar_sq_one hh]
    have hfac : h - h * t = h * (1 - t) := by ring
    rw [hfac, map_mul, map_mul]
    calc (quadraticChar F h * quadraticChar F t) *
          (quadraticChar F h * quadraticChar F (1 - t))
        = (quadraticChar F h * quadraticChar F h) *
            (quadraticChar F t * quadraticChar F (1 - t)) := by ring
      _ = quadraticChar F t * quadraticChar F (1 - t) := by rw [hh2, one_mul]
  rw [hsub, ← jacobiSum]
  have := jacobiSum_nontrivial_inv (R := ℤ) (χ := quadraticChar F) (quadraticChar_ne_one hF)
  rwa [hinv] at this

/-- 奇特征下 `4 a` 是平方当且仅当 `a` 是平方。 -/
theorem isSquare_four_mul (h2 : (2 : F) ≠ 0) (a : F) :
    IsSquare (4 * a) ↔ IsSquare a := by
  constructor
  · rintro ⟨y, hy⟩
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    refine ⟨y * (2 : F)⁻¹, ?_⟩
    refine mul_left_cancel₀ h4 ?_
    rw [hy]
    field_simp
    ring
  · rintro ⟨y, hy⟩
    refine ⟨2 * y, ?_⟩
    rw [hy]
    ring

/-- `a ≠ 0` 时，`T ^ 2 - a` 不可约当且仅当 `a` 非平方。 -/
theorem irreducible_X_sq_sub_iff (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    Irreducible (X ^ 2 - C a) ↔ ¬ IsSquare a := by
  have hcp : (X : F[X]) ^ 2 - C a = quadPoly 0 (-a) := by
    unfold quadPoly
    simp
    rw [sub_eq_add_neg]
  rw [hcp, quadPoly_irreducible_iff_not_isSquare h2 (b := 0) (c := -a)]
  have hd : (0 : F) ^ 2 - 4 * -a = 4 * a := by ring
  rw [hd]
  constructor
  · intro h hsa
    exact h ((isSquare_four_mul h2 a).mpr hsa)
  · intro h hsa
    exact h ((isSquare_four_mul h2 a).mp hsa)

/-- 单点“两端都不可约”的指示量（取值 `0` 或 `1`）。 -/
noncomputable def pairIndicator (h a : F) : ℤ := by
  classical
  exact if Irreducible (X ^ 2 - C a) ∧ Irreducible (X ^ 2 - C (h - a)) then 1 else 0

/-- 逐点投影恒等式：`a ≠ 0, h` 时，“两端都不可约”的指示量乘以 `4`，
等于 `(1 - χ a) (1 - χ (h - a))`。这给出导数读数与特征投影的精确对齐。 -/
theorem four_mul_indicator_eq (h2 : (2 : F) ≠ 0) {h a : F} (ha : a ≠ 0) (hah : a ≠ h) :
    4 * pairIndicator h a
      = (1 - quadraticChar F a) * (1 - quadraticChar F (h - a)) := by
  unfold pairIndicator
  classical
  have hha : h - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hah)
  have hIa : Irreducible (X ^ 2 - C a) ↔ ¬ IsSquare a := irreducible_X_sq_sub_iff h2 ha
  have hIb : Irreducible (X ^ 2 - C (h - a)) ↔ ¬ IsSquare (h - a) :=
    irreducible_X_sq_sub_iff h2 hha
  by_cases hP : Irreducible (X ^ 2 - C a) ∧ Irreducible (X ^ 2 - C (h - a))
  · rw [if_pos hP]
    have hsa : ¬ IsSquare a := hIa.mp hP.1
    have hsb : ¬ IsSquare (h - a) := hIb.mp hP.2
    have hχa : quadraticChar F a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsa
    have hχb : quadraticChar F (h - a) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hsb
    rw [hχa, hχb]
    norm_num
  · rw [if_neg hP]
    rw [mul_zero]
    by_cases hsa : IsSquare a
    · have hχa : quadraticChar F a = 1 := (quadraticChar_one_iff_isSquare ha).mpr hsa
      rw [hχa]
      ring
    · have hsb : IsSquare (h - a) := by
        by_contra hnsb
        exact hP ⟨hIa.mpr hsa, hIb.mpr hnsb⟩
      have hχb : quadraticChar F (h - a) = 1 :=
        (quadraticChar_one_iff_isSquare hha).mpr hsb
      rw [hχb]
      ring

end FormalDerivativeParity
