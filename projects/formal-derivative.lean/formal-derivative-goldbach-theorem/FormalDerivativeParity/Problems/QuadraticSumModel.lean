import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import FormalDerivativeParity.Problems.PolynomialQuadratic
import FormalDerivativeParity.Problems.PolynomialExample

/-!
# 二次固定和模型：不可约对的精确计数

取奇特征有限域 `F`、固定 `h : F`、`h ≠ 0`，考察固定和分解

    F_a = T ^ 2 - a,   G_a = T ^ 2 - (h - a),   F_a + G_a = 2 T ^ 2 - h.

`a ≠ 0, h` 时 `T ^ 2 - a` 不可约当且仅当 `a` 非平方，所以“两端都不可约”的
指示量与二次特征投影 `(1 - χ a) (1 - χ (h - a)) / 4` 一致。沿固定和把指示量
求和，再用 Jacobi 和的移位恒等式 `∑ a, χ a χ (h - a) = -χ (-1)`，即得精确个数

    #{(F_a, G_a) 两端都不可约} = (q - 2 + 2 χ h - χ (-1)) / 4.

本模块形式化这条链的全部代数核心：特征移位和（Jacobi 和）、`T ^ 2 - a`
的不可约判据、逐点投影恒等式，以及求和收尾得到的精确个数
`pairIndicator_sum_boxed`。末尾的三次负例 `old_projection_fails_on_cubics`
说明“有理根数”读数在无重三次式上不再是不可约指示量。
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

/-- `X ^ 2` 可约：两个因子都是 `X`，均非单位。 -/
theorem not_irreducible_X_sq : ¬ Irreducible ((X : F[X]) ^ 2) := by
  intro hI
  rcases hI.isUnit_or_isUnit (pow_two X) with hu | hu
  · exact not_isUnit_X hu
  · exact not_isUnit_X hu

/-- 端点 `a = 0` 处指示量为 `0`：`T ^ 2 - 0 = T ^ 2` 可约。 -/
theorem pairIndicator_zero (h : F) : pairIndicator h 0 = 0 := by
  classical
  unfold pairIndicator
  rw [if_neg]
  intro hP
  have h1 : (X : F[X]) ^ 2 - C (0 : F) = X ^ 2 := by simp
  exact not_irreducible_X_sq (h1 ▸ hP.1)

/-- 端点 `a = h` 处指示量为 `0`：`T ^ 2 - (h - h) = T ^ 2` 可约。 -/
theorem pairIndicator_self (h : F) : pairIndicator h h = 0 := by
  classical
  unfold pairIndicator
  rw [if_neg]
  intro hP
  have h2 : (X : F[X]) ^ 2 - C (h - h) = X ^ 2 := by simp
  exact not_irreducible_X_sq (h2 ▸ hP.2)

/-- **盒式公式**：沿固定和求和，两端都不可约的 `a` 的个数为
`#{a ∈ F | F_a 与 G_a 都不可约}`，满足
`4 * # = q - 2 + 2 χ h - χ (-1)`。
端点 `a = 0, h` 的指示量为 `0`，故全和即 `F ∖ {0, h}` 上的计数。 -/
theorem pairIndicator_sum_boxed (h2 : (2 : F) ≠ 0) (hF : ringChar F ≠ 2)
    {h : F} (hh : h ≠ 0) :
    (4 : ℤ) * ∑ a : F, pairIndicator h a
      = (Fintype.card F : ℤ) - 2 + 2 * quadraticChar F h - quadraticChar F (-1) := by
  classical
  set s := Finset.univ \ ({0, h} : Finset F) with hs
  have hmem : ∀ a : F, a ∈ s ↔ a ≠ 0 ∧ a ≠ h := by
    intro a
    simp [s]
  have hpoint : ∀ a ∈ s, (4 : ℤ) * pairIndicator h a
      = (1 - quadraticChar F a) * (1 - quadraticChar F (h - a)) := by
    intro a ha
    rw [hmem] at ha
    exact four_mul_indicator_eq h2 ha.1 ha.2
  have hsum1 : ∑ a ∈ s, (1 : ℤ) = (Fintype.card F : ℤ) - 2 := by
    have h2le : 2 ≤ Fintype.card F := by
      have : 1 < Fintype.card F := Fintype.one_lt_card
      omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hs,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_pair (Ne.symm hh), Finset.card_univ, Nat.cast_sub h2le]
    norm_num
  have hsum2 : ∑ a ∈ s, quadraticChar F a = -quadraticChar F h := by
    have h1 := Finset.sum_sdiff (Finset.subset_univ ({0, h} : Finset F))
      (f := fun a => quadraticChar F a)
    rw [← hs, quadraticChar_sum_zero hF, Finset.sum_pair (Ne.symm hh)] at h1
    simp only [quadraticChar_zero, zero_add] at h1
    linarith
  have hsum3 : ∑ a ∈ s, quadraticChar F (h - a) = -quadraticChar F h := by
    have hbij : ∑ a ∈ s, quadraticChar F (h - a) = ∑ a ∈ s, quadraticChar F a := by
      refine Finset.sum_bij' (fun a _ => h - a) (fun a _ => h - a) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        rw [hmem] at ha ⊢
        exact ⟨sub_ne_zero.mpr (Ne.symm ha.2),
          fun hc => ha.1 (sub_right_inj.mp (by rw [sub_zero]; exact hc))⟩
      · intro b hb
        rw [hmem] at hb ⊢
        exact ⟨sub_ne_zero.mpr (Ne.symm hb.2),
          fun hc => hb.1 (sub_right_inj.mp (by rw [sub_zero]; exact hc))⟩
      · intro a _
        exact sub_sub_cancel h a
      · intro b _
        exact sub_sub_cancel h b
      · intro a _
        rfl
    rw [hbij, hsum2]
  have hsum4 : ∑ a ∈ s, quadraticChar F a * quadraticChar F (h - a)
      = -quadraticChar F (-1) := by
    have h1 := Finset.sum_sdiff (Finset.subset_univ ({0, h} : Finset F))
      (f := fun a => quadraticChar F a * quadraticChar F (h - a))
    rw [← hs, quadraticChar_twisted_sum hF hh, Finset.sum_pair (Ne.symm hh)] at h1
    simp only [quadraticChar_zero, mul_zero, zero_mul, sub_self, add_zero] at h1
    linarith
  calc (4 : ℤ) * ∑ a : F, pairIndicator h a
      = ∑ a : F, (4 : ℤ) * pairIndicator h a := Finset.mul_sum _ _ _
    _ = ∑ a ∈ s, (4 : ℤ) * pairIndicator h a
        + ∑ a ∈ ({0, h} : Finset F), (4 : ℤ) * pairIndicator h a := by
        have hsd := Finset.sum_sdiff (Finset.subset_univ ({0, h} : Finset F))
          (f := fun a => (4 : ℤ) * pairIndicator h a)
        rw [← hs] at hsd
        exact hsd.symm
    _ = ∑ a ∈ s, (1 - quadraticChar F a) * (1 - quadraticChar F (h - a))
        + ((4 : ℤ) * pairIndicator h 0 + (4 : ℤ) * pairIndicator h h) := by
        rw [Finset.sum_congr rfl hpoint,
          Finset.sum_pair (Ne.symm hh) (f := fun a => (4 : ℤ) * pairIndicator h a)]
    _ = ∑ a ∈ s, (1 - quadraticChar F a) * (1 - quadraticChar F (h - a)) := by
        rw [pairIndicator_zero h, pairIndicator_self h]
        simp
    _ = ∑ a ∈ s, ((1 : ℤ) - quadraticChar F a - quadraticChar F (h - a)
        + quadraticChar F a * quadraticChar F (h - a)) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = ∑ a ∈ s, (1 : ℤ) - ∑ a ∈ s, quadraticChar F a
        - ∑ a ∈ s, quadraticChar F (h - a)
        + ∑ a ∈ s, quadraticChar F a * quadraticChar F (h - a) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = (Fintype.card F : ℤ) - 2 + 2 * quadraticChar F h - quadraticChar F (-1) := by
        rw [hsum1, hsum2, hsum3, hsum4]
        ring

section CubicCounterexample

/-- `𝔽₅` 上的无重三次式 `(T - 1)(T ^ 2 + 2)`：可约、`Ω = 2`、恰有一个有理根。 -/
noncomputable def cubicMixed : F5[X] := linearPoly (1 : F5) * fIrr

theorem cubicMixed_reducible : ¬ Irreducible cubicMixed := by
  intro hI
  rcases hI.isUnit_or_isUnit (show cubicMixed = linearPoly (1 : F5) * fIrr from rfl)
    with hu | hu
  · rw [Polynomial.isUnit_iff_degree_eq_zero] at hu
    have hd : (linearPoly (1 : F5)).degree = 1 := by
      simpa [linearPoly] using degree_X_sub_C (1 : F5)
    rw [hd] at hu
    exact absurd hu (by decide)
  · rw [fIrr, Polynomial.isUnit_iff_degree_eq_zero] at hu
    rw [quadPoly_degree (K := F5) 0 2] at hu
    exact absurd hu (by decide)

theorem omega_cubicMixed : omegaPoly cubicMixed = 2 := by
  rw [cubicMixed,
    omegaPoly_mul (a := linearPoly (1 : F5)) (b := fIrr)
      (linearPoly_monic 1).ne_zero (quadPoly_monic (K := F5) 0 2).ne_zero,
    omegaPoly_irreducible (linearPoly_irreducible 1),
    omegaPoly_irreducible fIrr_irreducible]

theorem cubicMixed_eval_eq (x : F5) : cubicMixed.eval x = (x - 1) * (x ^ 2 + 2) := by
  unfold cubicMixed linearPoly
  rw [fIrr, quadPoly, eval_mul]
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_add, eval_mul, zero_mul, mul_zero,
    sub_zero]
  ring

/-- `cubicMixed` 恰有一个有理根：`T = 1`。 -/
theorem cubicMixed_root_count :
    (Finset.univ.filter fun x : F5 => cubicMixed.eval x = 0).card = 1 := by
  have hno : ∀ y : F5, y ^ 2 + 2 ≠ 0 := by decide
  apply Finset.card_eq_one.mpr
  refine ⟨1, Finset.ext fun x => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [cubicMixed_eval_eq]
  constructor
  · intro hx
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hx with h1 | h2
    · exact sub_eq_zero.mp h1
    · exact absurd h2 (hno x)
  · intro hx
    rw [hx]
    simp

/-- 旧投影 `1 - r / 2`：在 `cubicMixed` 上取 `1 / 2`。 -/
noncomputable def oldProjection (f : F5[X]) : ℚ :=
  1 - (Finset.univ.filter (fun x : F5 => f.eval x = 0)).card / 2

theorem oldProjection_cubicMixed : oldProjection cubicMixed = 1 / 2 := by
  unfold oldProjection
  rw [cubicMixed_root_count]
  norm_num

/-- **三次负例**：`cubicMixed` 可约（指示量应为 `0`）且 `Ω = 2`，
但旧投影 `1 - r / 2` 取 `1 / 2`，既非 `0` 也非 `1`。
二次式上“有理根数除以 `2`”的投影在三次式上不再是不可约指示量；
要区分 `Ω = 1, 2, 3`，需要按因子次数分级的新读数。 -/
theorem old_projection_fails_on_cubics :
    ¬ Irreducible cubicMixed ∧ omegaPoly cubicMixed = 2 ∧
      oldProjection cubicMixed = 1 / 2 ∧
      oldProjection cubicMixed ≠ 0 ∧ oldProjection cubicMixed ≠ 1 :=
  ⟨cubicMixed_reducible, omega_cubicMixed, oldProjection_cubicMixed,
    by rw [oldProjection_cubicMixed]; norm_num,
    by rw [oldProjection_cubicMixed]; norm_num⟩

end CubicCounterexample

end FormalDerivativeParity
