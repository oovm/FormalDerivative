import FormalDerivativeRiemann.DiagonalAllFields

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 特征 2 情形与全有限域上的统一 Weil 界（逻辑块 F2-h）

特征 2 时 `x ↦ x⁴` 双射（Frobenius 双射的平方），故按 `u = x⁴` 换元
`Σ_x χ(x⁴ − 1) = Σ_u χ(u − 1) = 0`（非平凡特征正交）。于是

* `3 ∤ q − 1`：F2-f 已给 `N_aff = q`；
* `3 ∣ q − 1`：`N_aff = q + 0 + 0 = q`（用 `fiber_cube_char` 与上面两条换元）。

合起来：

`diagonal_projective_bound_all`：对**任意有限域** `F`，
`‖#C(F) − (q + 1)‖ ≤ 6√q`（`C : Y³Z = X⁴ − Z⁴`，亏格 3）。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 特征 2 时 `x ↦ x⁴` 单射。 -/
theorem four_injective_of_char_two (h2 : (2 : F) = 0) :
    Function.Injective (fun x : F => x ^ 4) := by
  have hchar : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    have hsq : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
    rw [hsq]
    have hz : (2 : F) * a * b = 0 := by rw [h2]; ring
    rw [hz, add_zero]
  have h4 : ∀ a b : F, (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
    intro a b
    rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring, hchar a b, hchar (a ^ 2) (b ^ 2)]
    ring
  intro x y hxy
  have hxy' : x ^ 4 = y ^ 4 := hxy
  have hx : x = y + (x - y) := by ring
  have h4' : x ^ 4 = y ^ 4 + (x - y) ^ 4 := by
    conv_lhs => rw [hx]
    rw [h4]
  have hsum : y ^ 4 + (x - y) ^ 4 = y ^ 4 := by
    rw [← h4', hxy']
  have hzero : (x - y) ^ 4 = 0 := by
    have h : y ^ 4 + (x - y) ^ 4 = y ^ 4 + 0 := by
      rw [add_zero]
      exact hsum
    exact add_left_cancel h
  have hxy0 : x - y = 0 := (pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hzero
  exact sub_eq_zero.mp hxy0

/-- 特征 2、3 阶特征时 `Σ_x χ(x⁴ − 1) = 0`。 -/
theorem sum_cubic_x4_sub_one_eq_zero_of_char_two (h2 : (2 : F) = 0)
    {χ : MulChar F ℂ} (hχ : orderOf χ = 3) :
    (∑ x : F, χ (x ^ 4 - 1)) = 0 := by
  classical
  have hinj := four_injective_of_char_two h2
  let e : Equiv F F :=
    Equiv.ofBijective (fun x : F => x ^ 4) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hcoe : ∀ x : F, e x = x ^ 4 := fun x => rfl
  have h1 : (∑ x : F, χ (x ^ 4 - 1)) = ∑ u : F, χ (u - 1) := by
    calc (∑ x : F, χ (x ^ 4 - 1)) = ∑ x : F, χ (e x - 1) :=
          Finset.sum_congr rfl (fun x _ => by rw [hcoe x])
      _ = ∑ u : F, χ (u - 1) := e.sum_comp (fun u : F => χ (u - 1))
  rw [h1]
  have h2' : (∑ u : F, χ (u - 1)) = ∑ w : F, χ w := by
    let e2 : Equiv F F :=
      ⟨fun u => u - 1, fun w => w + 1, fun u => by ring, fun w => by ring⟩
    have hcoe2 : ∀ u : F, e2 u = u - 1 := fun u => rfl
    calc (∑ u : F, χ (u - 1)) = ∑ u : F, χ (e2 u) :=
          Finset.sum_congr rfl (fun u _ => by rw [hcoe2 u])
      _ = ∑ w : F, χ w := e2.sum_comp (fun w : F => χ w)
  rw [h2', MulChar.sum_eq_zero_of_ne_one (ne_one_of_orderOf_eq_three hχ)]

/-- 特征 2 时仿射点数恰为 `q`。 -/
theorem diagonal_affine_eq_card_of_char_two (h2 : (2 : F) = 0) :
    (∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) = (Fintype.card F : ℂ) := by
  classical
  by_cases h3 : (3 : ℕ) ∣ Fintype.card F - 1
  · obtain ⟨χ, hχ⟩ := exists_cubic_char h3
    have hχ2 : orderOf (χ ^ 2) = 3 := orderOf_sq_of_orderOf_three hχ
    have hsum1 : (∑ x : F, χ (x ^ 4 - 1)) = 0 :=
      sum_cubic_x4_sub_one_eq_zero_of_char_two h2 hχ
    have hsum2 : (∑ x : F, (χ (x ^ 4 - 1)) ^ 2) = 0 := by
      rw [Finset.sum_congr rfl (fun x _ =>
        (MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0) (x ^ 4 - 1)).symm)]
      exact sum_cubic_x4_sub_one_eq_zero_of_char_two h2 hχ2
    rw [Finset.sum_congr rfl (fun x _ => fiber_cube_char hχ (x ^ 4 - 1))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hsum1, hsum2]
    ring
  · exact sum_cube_fiber_eq_card h3

/-- **全有限域统一 Weil 界**：`‖#C(F) − (q + 1)‖ ≤ 6√q`。 -/
theorem diagonal_projective_bound_all :
    ‖(∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) + 1
        - ((Fintype.card F : ℂ) + 1)‖ ≤ 6 * Real.sqrt (Fintype.card F) := by
  by_cases h2 : (2 : F) = 0
  · rw [diagonal_affine_eq_card_of_char_two h2]
    have h0 : (Fintype.card F : ℂ) + 1 - ((Fintype.card F : ℂ) + 1) = 0 := by ring
    rw [h0, norm_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · exact diagonal_projective_bound_odd_char h2

end Diagonal
end FormalDerivativeRiemann
