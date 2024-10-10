import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# `E: y² = x(x-1)(x-2)` 的纤维计数界

对任意特征 `5` 的有限域 `F`（覆盖 `Q = 5^j`），证明仿射点数
`N_fin ≤ 2Q - 3`：

* 三个根纤维 `x = 0,1,2` 各恰有一个点 `(a,0)`；
* 其余每个纤维 `y² = M(a)` 至多两个点。

这是独立于 Stepanov 辅助函数的基准。`Q = 5` 时确有 `7` 个有限点，取等。
-/

namespace FormalDerivativeRiemann

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 5]

/-- 曲线右端 `M(x) = x(x-1)(x-2)`。 -/
def M2 (x : F) : F :=
  x * (x - 1) * (x - 2)

/-- 纤维 `{y | y² = M(a)}`。 -/
def fiber2 (a : F) : Finset F :=
  Finset.univ.filter (fun y => y ^ 2 = M2 a)

/-- 仿射点类型。 -/
abbrev AffinePoint2 := {p : F × F // p.2 ^ 2 = M2 p.1}

/-- 纤维类型。 -/
abbrev Fiber2 (a : F) := {y : F // y ^ 2 = M2 a}

/-- 纤维类型的基数等于纤维 Finset 的基数。 -/
theorem fiber2_card_eq (a : F) :
    Fintype.card (Fiber2 (F := F) a) = (fiber2 (F := F) a).card := by
  rw [Fintype.card_subtype]
  rfl

/-- 平方相等则相等或相反。 -/
theorem sq_eq_sq_iff_eq_or_eq_neg (x y : F) :
    x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have h' : (x - y) * (x + y) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h2
    · left
      linear_combination h1
    · right
      linear_combination h2
  · rintro (rfl | rfl) <;> ring

/-- 每个纤维至多两个点。 -/
theorem fiber2_card_le_two (a : F) : (fiber2 (F := F) a).card ≤ 2 := by
  by_cases h : (fiber2 (F := F) a).Nonempty
  · rcases h with ⟨y0, hy0⟩
    rw [fiber2, mem_filter] at hy0
    have hsub : fiber2 (F := F) a ⊆ {y0, -y0} := by
      intro y hy
      rw [fiber2, mem_filter] at hy
      have hy' : y ^ 2 = y0 ^ 2 := by rw [hy.2, hy0.2]
      rcases (sq_eq_sq_iff_eq_or_eq_neg y y0).mp hy' with h | h
      · simp [h]
      · simp [h]
    calc (fiber2 (F := F) a).card ≤ ({y0, -y0} : Finset F).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := by
          calc ({y0, -y0} : Finset F).card ≤ ({-y0} : Finset F).card + 1 :=
                Finset.card_insert_le _ _
            _ = 2 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h]
    simp

/-- 若 `M(a) = 0`，纤维恰有一个点。 -/
theorem fiber2_card_one_of_root {a : F} (ha : M2 a = 0) :
    (fiber2 (F := F) a).card = 1 := by
  have hsingle : fiber2 (F := F) a = {0} := by
    apply Finset.ext
    intro y
    rw [fiber2, mem_filter, mem_singleton]
    constructor
    · rintro ⟨_, hy⟩
      have hy0 : y ^ 2 = 0 := by rwa [ha] at hy
      have hy' : y * y = 0 := by simpa [pow_two] using hy0
      exact mul_self_eq_zero.mp hy'
    · intro hy
      subst hy
      simp [ha]
  rw [hsingle, Finset.card_singleton]

/-- 三个根。 -/
def roots2 : Finset F :=
  {0, 1, 2}

theorem roots2_card : (roots2 (F := F)).card = 3 := by
  have h01 : (0 : F) ≠ 1 := by norm_num
  have h02 : (0 : F) ≠ 2 := by
    intro h
    have h' : ((2 : ℕ) : F) = 0 := h.symm
    rw [CharP.cast_eq_zero_iff F 5 2] at h'
    norm_num at h'
  have h12 : (1 : F) ≠ 2 := by
    intro h
    have h' : (1 : F) - 2 = 0 := sub_eq_zero.mpr h
    have h'' : (-1 : F) = 0 := by
      linear_combination h'
    exact (neg_ne_zero.mpr one_ne_zero) h''
  simp [roots2, h01, h02, h12]

/-- 仿射点数等于各纤维点数之和。 -/
theorem affine_card_eq_sum :
    Fintype.card (AffinePoint2 (F := F)) =
      ∑ a : F, Fintype.card (Fiber2 (F := F) a) := by
  let e : AffinePoint2 (F := F) ≃ Σ a : F, Fiber2 (F := F) a :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := by
        intro p
        rcases p with ⟨⟨a, b⟩, h⟩
        rfl
      right_inv := by
        intro s
        rcases s with ⟨a, y, h⟩
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

/-- **纤维计数基准**：`N_fin ≤ 2Q - 3`。 -/
theorem affine_point_bound :
    Fintype.card (AffinePoint2 (F := F)) ≤ 2 * Fintype.card F - 3 := by
  have hq : 3 ≤ Fintype.card F := by
    calc 3 = (roots2 (F := F)).card := roots2_card.symm
      _ ≤ Fintype.card F := Finset.card_le_univ _
  have hle : ∀ a : F, (Fintype.card (Fiber2 (F := F) a) : ℤ) ≤
      (if a ∈ roots2 (F := F) then (1 : ℤ) else 2) := by
    intro a
    by_cases ha : a ∈ roots2 (F := F)
    · rw [if_pos ha]
      have hroot : M2 a = 0 := by
        simp [roots2] at ha
        rcases ha with rfl | rfl | rfl <;> simp [M2]
      rw [fiber2_card_eq, fiber2_card_one_of_root hroot]
      norm_num
    · rw [if_neg ha]
      have h2 := fiber2_card_le_two (F := F) a
      rw [fiber2_card_eq]
      exact_mod_cast h2
  have hsumZ : (∑ a : F, (Fintype.card (Fiber2 (F := F) a) : ℤ)) ≤
      2 * (Fintype.card F : ℤ) - 3 := by
    calc (∑ a : F, (Fintype.card (Fiber2 (F := F) a) : ℤ))
        ≤ ∑ a : F, (if a ∈ roots2 (F := F) then (1 : ℤ) else 2) :=
          Finset.sum_le_sum (fun a _ => hle a)
      _ = 2 * (Fintype.card F : ℤ) - 3 := by
          have hpoint : ∀ a : F,
              (if a ∈ roots2 (F := F) then (1 : ℤ) else 2) =
                2 + (if a ∈ roots2 (F := F) then (-1 : ℤ) else 0) := by
            intro a
            split_ifs <;> norm_num
          simp_rw [hpoint]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          have hsum : (∑ a : F,
              (if a ∈ roots2 (F := F) then (-1 : ℤ) else 0)) =
                -((roots2 (F := F)).card : ℤ) := by
            rw [← Finset.sum_filter]
            simp
          rw [hsum, roots2_card]
          ring
  have hcardZ : (Fintype.card (AffinePoint2 (F := F)) : ℤ) =
      ∑ a : F, (Fintype.card (Fiber2 (F := F) a) : ℤ) := by
    rw [affine_card_eq_sum]
    push_cast
    rfl
  rw [← hcardZ] at hsumZ
  omega

end FormalDerivativeRiemann
