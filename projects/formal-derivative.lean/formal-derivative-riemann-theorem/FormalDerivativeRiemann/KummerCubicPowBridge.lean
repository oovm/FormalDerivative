import FormalDerivativeRiemann.KummerCubicTwistTotal
import FormalDerivativeRiemann.StepanovCubicGeneral

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 立方类与 `h` 次幂根计数的桥（逻辑块 S8c-1）

设 `3h = q − 1`、`ω` 为域内本原三次单位根、`g` 非立方。则

* `card_cubes_eq`：立方类 `Cu` 的基数等于 `h`；
* `cube_iff_pow_eq_one`：`w ≠ 0` 时 `w` 是立方 ⇔ `w^h = 1`；
* `fiber_card_eq_zero_of_pow_ne_one` / `fiber_card_eq_three_of_pow_eq_one`：
  方程 `y³ = w` 的纤维为 `0` / `3`；
* `curve_twist_card_eq`：扭曲曲线 `y³ = c·D(x)` 的点数等于
  `3·rootCount (D^h − C ((c^h)⁻¹)) + rootCount D`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section PowBridge

variable {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (h3F : (3 : F) ≠ 0)

include hω h3F

/-- `Cu` 的基数：`3h = q − 1` 且存在非立方元时 `|Cu| = h`。 -/
theorem card_cubes_eq {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g)
    (h : ℕ) (h3h : 3 * h = Fintype.card F - 1) :
    (Finset.univ.image (fun z : Fˣ => z ^ 3)).card = h := by
  classical
  have hcover := cubes_cover hω h3F hg
  obtain ⟨hd1, hd2, hd3⟩ := cubes_disjoint hω h3F hg
  have hout : Disjoint (Finset.univ.image (fun z : Fˣ => z ^ 3)
      ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3))
      (Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)) :=
    disjoint_union_left.mpr ⟨hd2, hd3⟩
  have hcard : (Finset.univ.image (fun z : Fˣ => z ^ 3)
      ∪ Finset.univ.image (fun z : Fˣ => g * z ^ 3)
      ∪ Finset.univ.image (fun z : Fˣ => g ^ 2 * z ^ 3)).card
      = 3 * (Finset.univ.image (fun z : Fˣ => z ^ 3)).card := by
    rw [Finset.card_union_of_disjoint hout]
    rw [Finset.card_union_of_disjoint hd1]
    rw [cubesMul_card hω h3F g, cubesMul_card hω h3F (g ^ 2)]
    ring
  have hq : Fintype.card Fˣ = 3 * (Finset.univ.image (fun z : Fˣ => z ^ 3)).card := by
    rw [← Finset.card_univ (α := Fˣ)]
    nth_rw 1 [hcover]
    rw [hcard]
  have hunits : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hmul : 3 * (Finset.univ.image (fun z : Fˣ => z ^ 3)).card = 3 * h := by
    rw [← hq, hunits, ← h3h]
  omega

/-- `#{x : f(x)^h = τ} = rootCount (f^h − C τ)`。 -/
theorem card_pow_eq_rootCount (f : F[X]) (τ : F) (h : ℕ) :
    (Finset.univ.filter (fun x : F => (f.eval x) ^ h = τ)).card
      = rootCount F (f ^ h - C τ) := by
  classical
  change (Finset.univ.filter (fun x : F => (f.eval x) ^ h = τ)).card
    = (Finset.univ.filter (fun x : F => (f ^ h - C τ).eval x = 0)).card
  congr 1
  apply Finset.filter_congr
  intro x _
  simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, sub_eq_zero]

/-- 非零元是立方 ⇔ 其 `h` 次幂为 `1`（`3h = q − 1`、`g` 非立方）。 -/
theorem cube_iff_pow_eq_one {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g)
    {h : ℕ} (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1) {w : F} (hw : w ≠ 0) :
    (∃ z : F, z ^ 3 = w) ↔ w ^ h = 1 := by
  classical
  constructor
  · rintro ⟨z, hzw⟩
    have hz : z ≠ 0 := by
      intro h0
      rw [h0] at hzw
      simp at hzw
      exact hw hzw.symm
    rw [← hzw, ← pow_mul, h3h, FiniteField.pow_card_sub_one_eq_one z hz]
  · intro hw1
    -- 核 `{z : z^h = 1}` 与立方类 `Cu` 相等：`Cu ⊆ 核`、`|Cu| = h ≥ |核|`
    have hsubK : Finset.univ.image (fun z : Fˣ => z ^ 3)
        ⊆ Finset.univ.filter (fun z : Fˣ => z ^ h = 1) := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Units.ext
      show (((x ^ 3 : Fˣ) ^ h : Fˣ) : F) = ((1 : Fˣ) : F)
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        ← pow_mul, h3h, FiniteField.pow_card_sub_one_eq_one (x : F) (Units.ne_zero x)]
      rfl
    have hKle : (Finset.univ.filter (fun z : Fˣ => z ^ h = 1)).card ≤ h := by
      have himgcard : (Finset.univ.filter (fun z : Fˣ => z ^ h = 1)).card
          = ((Finset.univ.filter (fun z : Fˣ => z ^ h = 1)).image
              (fun z : Fˣ => (z : F))).card := by
        rw [Finset.card_image_of_injective _ (fun a b hab => Units.ext hab)]
      rw [himgcard]
      have hsub : ((Finset.univ.filter (fun z : Fˣ => z ^ h = 1)).image
            (fun z : Fˣ => (z : F)))
          ⊆ Finset.univ.filter (fun y : F => (X ^ h - C (1 : F) : F[X]).eval y = 0) := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_filter] at hz
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hzv : ((z : Fˣ) : F) ^ h = 1 := by
          have := congrArg (fun u : Fˣ => (u : F)) hz.2
          simpa using this
        simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, hzv]
      refine (Finset.card_le_card hsub).trans ?_
      have hpoly : (X ^ h - C (1 : F) : F[X]) ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : F[X] => p.coeff h) h0
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc
        simp [hh.ne'] at hc
      exact (rootCount_le_natDegree _ hpoly).trans
        (le_of_eq (Polynomial.natDegree_X_pow_sub_C (1 : F)))
    have hcardCu : (Finset.univ.image (fun z : Fˣ => z ^ 3)).card = h :=
      card_cubes_eq hω h3F hg h h3h
    have hCK : Finset.univ.image (fun z : Fˣ => z ^ 3)
        = Finset.univ.filter (fun z : Fˣ => z ^ h = 1) :=
      Finset.eq_of_subset_of_card_le hsubK (by rw [hcardCu]; exact hKle)
    have hw' : (Units.mk0 w hw) ^ h = 1 := by
      apply Units.ext
      simpa using hw1
    have hmem : Units.mk0 w hw ∈ Finset.univ.image (fun z : Fˣ => z ^ 3) := by
      rw [hCK]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩
    obtain ⟨z', _, hz'⟩ := Finset.mem_image.mp hmem
    exact ⟨(z' : F), by simpa using congrArg (fun u : Fˣ => (u : F)) hz'⟩

/-- `w ≠ 0`、`w^h ≠ 1` 时方程 `y³ = w` 无解。 -/
theorem fiber_card_eq_zero_of_pow_ne_one
    {h : ℕ} (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1)
    {w : F} (hw : w ≠ 0) (hw1 : w ^ h ≠ 1) :
    (Finset.univ.filter (fun y : F => y ^ 3 = w)).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hy
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    simp at hy
    exact hw hy.symm
  apply hw1
  rw [← hy, ← pow_mul, h3h, FiniteField.pow_card_sub_one_eq_one y hy0]

/-- `w ≠ 0`、`w^h = 1` 时方程 `y³ = w` 恰有 `3` 个解。 -/
theorem fiber_card_eq_three_of_pow_eq_one {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g)
    {h : ℕ} (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1)
    {w : F} (hw : w ≠ 0) (hw1 : w ^ h = 1) :
    (Finset.univ.filter (fun y : F => y ^ 3 = w)).card = 3 := by
  obtain ⟨z, hz⟩ := (cube_iff_pow_eq_one hω h3F hg hh h3h hw).mpr hw1
  exact fiber_three_of_nonempty hω h3F hw hz

/-- **扭曲曲线点数 = `3·根计数 + 零点数`**。 -/
theorem curve_twist_card_eq {D : F[X]} {g : Fˣ} (hg : ¬∃ u : Fˣ, u ^ 3 = g)
    {h : ℕ} (hh : 0 < h) (h3h : 3 * h = Fintype.card F - 1)
    {c : F} (hc : c ≠ 0) :
    (Finset.univ.filter (fun pt : F × F => pt.2 ^ 3 = c * D.eval pt.1)).card
      = 3 * rootCount F (D ^ h - C ((c ^ h)⁻¹)) + rootCount F D := by
  classical
  rw [pointCount_twist_eq_sum hω h3F D c]
  have hpoint : ∀ x : F,
      (Finset.univ.filter (fun y : F => y ^ 3 = c * D.eval x)).card
        = 3 * (if (D.eval x) ^ h = (c ^ h)⁻¹ then 1 else 0)
          + (if D.eval x = 0 then 1 else 0) := by
    intro x
    by_cases hDx : D.eval x = 0
    · have hne0 : (0 : F) ^ h ≠ (c ^ h)⁻¹ := by
        rw [zero_pow hh.ne']
        exact (inv_ne_zero (pow_ne_zero h hc)).symm
      have hone : (Finset.univ.filter (fun y : F => y ^ 3 = c * D.eval x)).card = 1 := by
        have hset : (Finset.univ.filter (fun y : F => y ^ 3 = c * D.eval x)) = {0} := by
          ext y
          rw [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hy⟩
            have hy0 : y ^ 3 = 0 := by rw [hy, hDx, mul_zero]
            exact eq_zero_of_pow_eq_zero hy0
          · rintro rfl
            exact ⟨Finset.mem_univ _, by rw [zero_pow (by norm_num), hDx, mul_zero]⟩
        rw [hset]
        simp
      rw [hone, hDx]
      simp [hne0]
    · have hw : c * D.eval x ≠ 0 := mul_ne_zero hc hDx
      by_cases hval : (D.eval x) ^ h = (c ^ h)⁻¹
      · have hcube : (c * D.eval x) ^ h = 1 := by
          rw [mul_pow, hval, mul_inv_cancel₀ (pow_ne_zero h hc)]
        rw [if_pos hval, if_neg hDx,
          fiber_card_eq_three_of_pow_eq_one hω h3F hg hh h3h hw hcube]
      · have hcube : (c * D.eval x) ^ h ≠ 1 := by
          intro hcon
          apply hval
          rw [mul_pow] at hcon
          calc (D.eval x) ^ h
              = ((c ^ h)⁻¹ * (c ^ h)) * (D.eval x) ^ h := by
                rw [inv_mul_cancel₀ (pow_ne_zero h hc), one_mul]
            _ = (c ^ h)⁻¹ * ((c ^ h) * (D.eval x) ^ h) := by ring
            _ = (c ^ h)⁻¹ * 1 := by rw [hcon]
            _ = (c ^ h)⁻¹ := mul_one _
        rw [if_neg hval, if_neg hDx,
          fiber_card_eq_zero_of_pow_ne_one hω h3F hh h3h hw hcube]
  calc (∑ x : F, (Finset.univ.filter (fun y : F => y ^ 3 = c * D.eval x)).card)
      = ∑ x : F, (3 * (if (D.eval x) ^ h = (c ^ h)⁻¹ then 1 else 0)
          + (if D.eval x = 0 then 1 else 0)) :=
        Finset.sum_congr rfl (fun x _ => hpoint x)
    _ = 3 * ∑ x : F, (if (D.eval x) ^ h = (c ^ h)⁻¹ then (1 : ℕ) else 0)
          + ∑ x : F, (if D.eval x = 0 then (1 : ℕ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 3 * rootCount F (D ^ h - C ((c ^ h)⁻¹)) + rootCount F D := by
        simp only [Finset.sum_boole, Nat.cast_id]
        rw [card_pow_eq_rootCount hω h3F]
        rfl

end PowBridge

end FormalDerivativeRiemann
