import FormalDerivativeRiemann.DiagonalWeilBound

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `3 ∤ q − 1` 时对角曲线恰有 `q + 1` 个点（逻辑块 F2-f）

`3 ∤ #F − 1` 时 `gcd(3, #Fˣ) = 1`，故立方映射 `x ↦ x³` 在 `F` 上双射
（单射：`(x/y)³ = 1` 迫使 `orderOf (x/y) ∣ gcd(3, q−1) = 1`；有限 ⇒ 满射）。
于是每个 `a` 的纤维 `#{y : y³ = a} = 1`，仿射点数恰为 `q`，射影点数恰为 `q + 1`。

至此 `y³ = x⁴ − 1` 的三类情形全部闭合：

* `3 ∤ q − 1`：误差 `0`（本块）；
* `3 ∣ q − 1` 且 `−1` 非平方：`≤ 2√q`（F2-e2b）；
* `12 ∣ q − 1`：`≤ 6√q`（F2-c4）。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `3 ∤ (#F − 1)` 时 `gcd(3, #F − 1) = 1`。 -/
theorem gcd_three_card_sub_one (h : ¬ (3 : ℕ) ∣ Fintype.card F - 1) :
    Nat.gcd 3 (Fintype.card F - 1) = 1 := by
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three (Nat.gcd 3 (Fintype.card F - 1))
    (Nat.gcd_dvd_left 3 (Fintype.card F - 1)) with h1 | h1
  · exact h1
  · exfalso
    apply h
    rw [← h1]
    exact Nat.gcd_dvd_right 3 (Fintype.card F - 1)

/-- `3 ∤ (#F − 1)` 时立方映射在单位群上单射。 -/
theorem cube_injective_units (h : ¬ (3 : ℕ) ∣ Fintype.card F - 1) :
    Function.Injective (fun u : Fˣ => u ^ 3) := by
  have hgcd : Nat.gcd 3 (Fintype.card F - 1) = 1 := gcd_three_card_sub_one h
  intro u v huv
  have huv' : u ^ 3 = v ^ 3 := huv
  have hz3 : (u * v⁻¹) ^ 3 = 1 := by
    rw [mul_pow, inv_pow, huv', mul_inv_cancel]
  have hd1 : orderOf (u * v⁻¹) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hz3
  have hd2 : orderOf (u * v⁻¹) ∣ Fintype.card F - 1 := by
    rw [← Fintype.card_units]
    exact orderOf_dvd_of_pow_eq_one pow_card_eq_one
  have hd : orderOf (u * v⁻¹) ∣ 1 := by
    rw [← hgcd]
    exact Nat.dvd_gcd hd1 hd2
  have h1 : u * v⁻¹ = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
  rw [mul_inv_eq_one] at h1
  exact h1

/-- **立方纤维恒为 1**：`3 ∤ (#F − 1)` 时 `#{y : y³ = a} = 1`。 -/
theorem card_cube_eq_one (h : ¬ (3 : ℕ) ∣ Fintype.card F - 1) (a : F) :
    Nat.card {y : F | y ^ 3 = a} = 1 := by
  classical
  have hinj : Function.Injective (fun u : Fˣ => u ^ 3) := cube_injective_units h
  rcases eq_or_ne a 0 with rfl | ha
  · have hset : {y : F | y ^ 3 = (0 : F)} = {0} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun hy => (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hy,
        fun hy => by rw [hy]; norm_num⟩
    rw [hset, Nat.card_eq_fintype_card]
    haveI : Unique {y // y ∈ ({0} : Set F)} :=
      ⟨⟨0, by simpa using (Set.mem_singleton_iff (0 : F)).mpr rfl⟩,
        fun x => Subtype.ext (Set.mem_singleton_iff.mp x.property)⟩
    rw [Fintype.card_unique]
  · have hcardeq : Nat.card {y : F | y ^ 3 = a}
        = Nat.card {u : Fˣ | u ^ 3 = Units.mk0 a ha} := by
      refine Nat.card_congr
        { toFun := fun y => ⟨Units.mk0 (y : F) (by
              rintro hy0
              apply ha
              rw [← y.property, hy0]
              norm_num),
            Units.ext (by
              rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0]
              exact y.property)⟩
          invFun := fun u => ⟨((u : Fˣ) : F), by
            have h1 : ((u ^ 3 : Fˣ) : F) = ((Units.mk0 a ha : Fˣ) : F) := by
              rw [u.property]
            rwa [Units.val_pow_eq_pow_val, Units.val_mk0] at h1⟩
          left_inv := fun y => Subtype.ext rfl
          right_inv := fun u => Subtype.ext (Units.ext rfl) }
    have hunit : Nat.card {u : Fˣ | u ^ 3 = Units.mk0 a ha} = 1 := by
      obtain ⟨u0, hu0⟩ : ∃ u : Fˣ, u ^ 3 = Units.mk0 a ha :=
        Finite.injective_iff_surjective.mp hinj (Units.mk0 a ha)
      have hset : {u : Fˣ | u ^ 3 = Units.mk0 a ha} = {u0} := by
        ext u
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        exact ⟨fun hu => hinj (show u ^ 3 = u0 ^ 3 from by rw [hu, hu0]),
          fun hu => by rw [hu]; exact hu0⟩
      rw [hset, Nat.card_eq_fintype_card]
      haveI : Unique {u // u ∈ ({u0} : Set Fˣ)} :=
        ⟨⟨u0, by simpa using (Set.mem_singleton_iff u0).mpr rfl⟩,
          fun x => Subtype.ext (Set.mem_singleton_iff.mp x.property)⟩
      rw [Fintype.card_unique]
    rw [hcardeq, hunit]

/-- `3 ∤ (#F − 1)` 时仿射点数恰为 `q`。 -/
theorem sum_cube_fiber_eq_card (h : ¬ (3 : ℕ) ∣ Fintype.card F - 1) :
    (∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) = (Fintype.card F : ℂ) := by
  have h1 : ∀ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ) = 1 := fun x => by
    rw [card_cube_eq_one h (x ^ 4 - 1), Nat.cast_one]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- **`3 ∤ (#F − 1)` 时的射影点数界**（误差为零）。 -/
theorem diagonal_projective_bound_of_three_not_dvd
    (h : ¬ (3 : ℕ) ∣ Fintype.card F - 1) :
    ‖(∑ x : F, (Nat.card {y : F | y ^ 3 = x ^ 4 - 1} : ℂ)) + 1
        - ((Fintype.card F : ℂ) + 1)‖ ≤ 6 * Real.sqrt (Fintype.card F) := by
  rw [sum_cube_fiber_eq_card h]
  have h0 : (Fintype.card F : ℂ) + 1 - ((Fintype.card F : ℂ) + 1) = 0 := by ring
  rw [h0, norm_zero]
  exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

end Diagonal
end FormalDerivativeRiemann
