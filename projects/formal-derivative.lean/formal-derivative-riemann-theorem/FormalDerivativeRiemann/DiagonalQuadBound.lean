import FormalDerivativeRiemann.DiagonalQuadFiber
import FormalDerivativeRiemann.DiagonalWeilBound

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `q ≡ 3 (mod 4)` 时对角曲线的 `2√q` 界（逻辑块 F2-e2b）

`−1` 非平方时没有 4 阶特征，但把 F2-e2a 的四次纤维计数
`#{x : x⁴ = y} = 1 + η(y)` 代入逐点分组：

`Σ_x χ(x⁴ − 1) = Σ_y (1 + η y)·χ(y − 1)`
`= Σ_y χ(y − 1) + Σ_y η(y)χ(y − 1)`
`= 0 + χ(−1)·J(χ, η)`，

因为 `Σ_y χ(y−1) = Σ_w χ(w) = 0`（非平凡特征正交），而 `y ↦ 1 − y` 把第二项
化为 `χ(−1)Σ_t χ(t)η(1−t) = χ(−1)J(χ,η)`。于是

`‖N_aff − q‖ ≤ 2√q`（两项各 `√q`）。

这与 F2-c4 的 `12 ∣ q − 1` 情形互补：两条合起来覆盖全部 `3 ∣ q − 1` 的有限域。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 二次特征（ℂ 值）平方为 `1`。 -/
theorem quadCharC_mul_self : quadCharC (F := F) * quadCharC = 1 := by
  ext a
  rw [MulChar.mul_apply, quadCharC_apply,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr a.ne_zero)]
  rcases quadraticChar_dichotomy a.ne_zero with h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num

/-- 二次特征（ℂ 值）非平凡。 -/
theorem quadCharC_ne_one (hneg : ¬ IsSquare (-1 : F)) : quadCharC (F := F) ≠ 1 := by
  intro h
  have h1 : quadCharC (F := F) (-1) = (1 : MulChar F ℂ) (-1) := by rw [h]
  rw [quadCharC_neg_one hneg,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))] at h1
  norm_num at h1

/-- `χ` 3 阶、`η` 二次时 `χ·η ≠ 1`。 -/
theorem mul_quadCharC_ne_one {χ : MulChar F ℂ} (hχ : orderOf χ = 3)
    (hηne : quadCharC (F := F) ≠ 1) (hηsq : quadCharC (F := F) * quadCharC = 1) :
    χ * quadCharC (F := F) ≠ 1 := by
  intro h
  have hχ3 : χ ^ 3 = 1 := by rw [← hχ]; exact pow_orderOf_eq_one χ
  have hη3 : quadCharC (F := F) ^ 3 = quadCharC (F := F) := by
    have hsplit : quadCharC (F := F) ^ 3
        = quadCharC (F := F) ^ 2 * quadCharC (F := F) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one]
    rw [hsplit, pow_two, hηsq, one_mul]
  have h3 : (χ * quadCharC (F := F)) ^ 3 = quadCharC (F := F) := by
    rw [mul_pow, hχ3, hη3, one_mul]
  have hone : (χ * quadCharC (F := F)) ^ 3 = (1 : MulChar F ℂ) ^ 3 := by rw [h]
  rw [h3, one_pow] at hone
  exact hηne hone

/-- `Σ_x χ(x⁴ − 1) = χ(−1)·J(χ, η)`（`q` 奇、`−1` 非平方）。 -/
theorem sum_cubic_x4_sub_one_quad {χ : MulChar F ℂ} (hχ : orderOf χ = 3)
    (h2 : (2 : F) ≠ 0) (hneg : ¬ IsSquare (-1 : F)) :
    (∑ x : F, χ (x ^ 4 - 1)) = χ (-1) * jacobiSum χ (quadCharC (F := F)) := by
  classical
  have hne : χ ≠ 1 := ne_one_of_orderOf_eq_three hχ
  calc (∑ x : F, χ (x ^ 4 - 1))
      _ = ∑ x : F, ∑ y : F, if y = x ^ 4 then χ (y - 1) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      _ = ∑ y : F, ∑ x : F, if y = x ^ 4 then χ (y - 1) else 0 := Finset.sum_comm
      _ = ∑ y : F, (∑ x : F, if y = x ^ 4 then (1 : ℂ) else 0) * χ (y - 1) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hyx : y = x ^ 4
        · rw [if_pos hyx, if_pos hyx, one_mul]
        · rw [if_neg hyx, if_neg hyx, zero_mul]
      _ = ∑ y : F, ((Finset.univ.filter (fun x : F => x ^ 4 = y)).card : ℂ) * χ (y - 1) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        congr 1
        rw [show (∑ x : F, if y = x ^ 4 then (1 : ℂ) else 0) =
            ∑ x : F, if x ^ 4 = y then (1 : ℂ) else 0 from
              Finset.sum_congr rfl (fun x _ => by
                by_cases hxy : x ^ 4 = y
                · rw [if_pos hxy.symm, if_pos hxy]
                · rw [if_neg (fun h => hxy h.symm), if_neg hxy])]
        rw [← Finset.sum_filter (p := fun x : F => x ^ 4 = y), Finset.sum_const, nsmul_eq_mul,
          mul_one]
      _ = ∑ y : F, (Nat.card {x : F | x ^ 4 = y} : ℂ) * χ (y - 1) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [natCard_eq_filter_card]
      _ = ∑ y : F, (1 + quadCharC (F := F) y) * χ (y - 1) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [card_x4_eq h2 hneg y]
      _ = (∑ y : F, χ (y - 1)) + ∑ y : F, quadCharC (F := F) y * χ (y - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [add_mul, one_mul]
      _ = 0 + ∑ y : F, quadCharC (F := F) y * χ (y - 1) := by
        rw [show (∑ y : F, χ (y - 1)) = 0 from by
          have h1 : (∑ y : F, χ (y - 1)) = ∑ w : F, χ w := by
            let e : Equiv F F :=
              ⟨fun y => y - 1, fun w => w + 1, fun y => by ring, fun w => by ring⟩
            have hcoe : ∀ y : F, e y = y - 1 := fun y => rfl
            calc (∑ y : F, χ (y - 1)) = ∑ y : F, χ (e y) :=
                  Finset.sum_congr rfl (fun y _ => by rw [hcoe y])
              _ = ∑ w : F, χ w := e.sum_comp (fun w => χ w)
          rw [h1, MulChar.sum_eq_zero_of_ne_one hne]]
      _ = 0 + χ (-1) * jacobiSum χ (quadCharC (F := F)) := by
        congr 1
        have hre : (∑ y : F, quadCharC (F := F) y * χ (y - 1))
            = ∑ t : F, quadCharC (F := F) (1 - t) * χ (-t) := by
          have hstep : (∑ t : F, quadCharC (F := F) (1 - t) * χ (-t))
              = ∑ y : F, quadCharC (F := F) y * χ (y - 1) := by
            let e : Equiv F F :=
              ⟨fun t => 1 - t, fun y => 1 - y, fun t => by ring, fun y => by ring⟩
            have hcoe : ∀ t : F, e t = 1 - t := fun t => rfl
            calc (∑ t : F, quadCharC (F := F) (1 - t) * χ (-t))
                = ∑ t : F, quadCharC (F := F) (e t) * χ ((e t) - 1) := by
                  refine Finset.sum_congr rfl (fun t _ => ?_)
                  rw [hcoe t]
                  have hsub : (1 - t) - 1 = -t := by ring
                  rw [hsub]
              _ = ∑ y : F, quadCharC (F := F) y * χ (y - 1) :=
                  e.sum_comp (fun y : F => quadCharC (F := F) y * χ (y - 1))
          exact hstep.symm
        rw [hre]
        have hterm : ∀ t : F, quadCharC (F := F) (1 - t) * χ (-t)
            = χ (-1) * (χ t * quadCharC (F := F) (1 - t)) := by
          intro t
          have hχneg : χ (-t) = χ (-1) * χ t := by
            rw [show -t = (-1) * t by ring, map_mul]
          rw [hχneg]
          ring
        rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.mul_sum, jacobiSum]
      _ = χ (-1) * jacobiSum χ (quadCharC (F := F)) := zero_add _

/-- **`q ≡ 3 (mod 4)` 情形的仿射点数界**：`‖N_aff − q‖ ≤ 2√q`。 -/
theorem diagonal_affine_bound_quad {χ : MulChar F ℂ} (hχ : orderOf χ = 3)
    (h2 : (2 : F) ≠ 0) (hneg : ¬ IsSquare (-1 : F)) :
    ‖(∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) - (Fintype.card F : ℂ)‖
      ≤ 2 * Real.sqrt (Fintype.card F) := by
  classical
  have hηne : quadCharC (F := F) ≠ 1 := quadCharC_ne_one hneg
  have hηsq : quadCharC (F := F) * quadCharC = 1 := quadCharC_mul_self
  have hχne : χ ≠ 1 := ne_one_of_orderOf_eq_three hχ
  have hχ2 : orderOf (χ ^ 2) = 3 := orderOf_sq_of_orderOf_three hχ
  have hχη : χ * quadCharC (F := F) ≠ 1 := mul_quadCharC_ne_one hχ hηne hηsq
  have hχ2η : χ ^ 2 * quadCharC (F := F) ≠ 1 :=
    mul_quadCharC_ne_one hχ2 hηne hηsq
  obtain ⟨θ, hθ⟩ := exists_addChar_ne_one (F := F)
  have hJ1 : ‖jacobiSum χ (quadCharC (F := F))‖ = Real.sqrt (Fintype.card F) :=
    norm_jacobiSum χ _ hχne hηne hχη θ hθ
  have hJ2 : ‖jacobiSum (χ ^ 2) (quadCharC (F := F))‖ = Real.sqrt (Fintype.card F) :=
    norm_jacobiSum (χ ^ 2) _ (ne_one_of_orderOf_eq_three hχ2) hηne hχ2η θ hθ
  have hS1 : (∑ x : F, χ (x ^ 4 - 1))
      = χ (-1) * jacobiSum χ (quadCharC (F := F)) :=
    sum_cubic_x4_sub_one_quad hχ h2 hneg
  have hS2 : (∑ x : F, (χ (x ^ 4 - 1)) ^ 2)
      = (χ ^ 2) (-1) * jacobiSum (χ ^ 2) (quadCharC (F := F)) := by
    rw [Finset.sum_congr rfl (fun x _ =>
      (MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0) (x ^ 4 - 1)).symm)]
    exact sum_cubic_x4_sub_one_quad hχ2 h2 hneg
  have hsum : (∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) - (Fintype.card F : ℂ)
      = (∑ x : F, χ (x ^ 4 - 1)) + (∑ x : F, (χ (x ^ 4 - 1)) ^ 2) := by
    rw [Finset.sum_congr rfl (fun x _ => fiber_cube_char hχ (x ^ 4 - 1))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [hsum, hS1, hS2]
  have h1 : χ (-1) = 1 := apply_neg_one_eq_one_of_orderOf_three hχ
  have h1' : (χ ^ 2) (-1) = 1 := apply_neg_one_eq_one_of_orderOf_three hχ2
  rw [h1, h1', one_mul, one_mul]
  calc ‖jacobiSum χ (quadCharC (F := F)) + jacobiSum (χ ^ 2) (quadCharC (F := F))‖
      ≤ ‖jacobiSum χ (quadCharC (F := F))‖
        + ‖jacobiSum (χ ^ 2) (quadCharC (F := F))‖ := norm_add_le _ _
    _ = 2 * Real.sqrt (Fintype.card F) := by rw [hJ1, hJ2]; ring

end Diagonal
end FormalDerivativeRiemann
