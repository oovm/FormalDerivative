import FormalDerivativeRiemann.CubicQuarticChar
import FormalDerivativeRiemann.KummerFiberCount
import Mathlib.NumberTheory.MulChar.Lemmas

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 对角曲线的特征纤维恒等式（逻辑块 F2-c2）

`F` 有限域、`χ : MulChar F ℂ` 阶为 3 时，对**所有** `a`（含 `a = 0`）一致地：

`#{y : y³ = a} = 1 + χ a + (χ a)²`

`MulChar` 带 `map_nonunit'`，任何特征在 `0` 处取 `0`，故 `a = 0` 两边同为 `1`。
`a ≠ 0` 时 `χ a = 1 ⟺ a` 是立方（生成元离散对数：`χ(g)` 是本原三次单位根），
右端由 `cubic_geom_sum` 二分给 `3` 或 `0`，与 G3a 三分律一致。
这是 F2-c（`y³ = x⁴ − 1` 的 Jacobi 展开）的纤维半边。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 阶为 3 的特征必非平凡。 -/
theorem ne_one_of_orderOf_eq_three {χ : MulChar F ℂ} (hχ : orderOf χ = 3) : χ ≠ 1 := by
  intro h
  rw [h, orderOf_one] at hχ
  norm_num at hχ

/-- 非零立方被 3 阶特征映到 `1`。 -/
theorem apply_eq_one_of_cube {χ : MulChar F ℂ} (hχ : orderOf χ = 3) {a : F}
    (ha : a ≠ 0) (ha' : ∃ y : F, y ^ 3 = a) : χ a = 1 := by
  obtain ⟨y, rfl⟩ := ha'
  have hy : y ≠ 0 := fun h => ha (by rw [h, pow_three, mul_zero, mul_zero])
  have hpow : χ ^ 3 = 1 := by rw [← hχ]; exact pow_orderOf_eq_one χ
  have h1 : (χ y) ^ 3 = 1 := by
    have h2 := DFunLike.congr_fun hpow y
    rwa [MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0),
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)] at h2
  exact (map_pow χ.toMonoidHom y 3).trans h1

/-- `a ≠ 0` 时 `χ a = 1` 蕴涵 `a` 是立方（生成元离散对数论证）。 -/
theorem cube_of_apply_eq_one {χ : MulChar F ℂ} (hχ : orderOf χ = 3) {a : F}
    (ha : a ≠ 0) (hχa : χ a = 1) : ∃ y : F, y ^ 3 = a := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hχg : χ (g : F) ≠ 1 := by
    intro h
    exact ne_one_of_orderOf_eq_three hχ
      ((MulChar.eq_iff hg χ 1).mpr (h.trans (MulChar.one_apply_coe g).symm))
  have hpow : χ ^ 3 = 1 := by rw [← hχ]; exact pow_orderOf_eq_one χ
  have hp3 : (χ (g : F)) ^ 3 = 1 := by
    have h1 := DFunLike.congr_fun hpow (g : F)
    rwa [MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0),
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (Units.ne_zero g))] at h1
  have hu3 : (χ.toUnitHom g : ℂˣ) ^ 3 = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, hp3, Units.val_one])
  have hord : orderOf (χ.toUnitHom g) = 3 := by
    have hd : orderOf (χ.toUnitHom g) ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hne : orderOf (χ.toUnitHom g) ≠ 1 := by
      intro h1
      apply hχg
      rw [← MulChar.coe_toUnitHom, orderOf_eq_one_iff.mp h1, Units.val_one]
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three (orderOf (χ.toUnitHom g)) hd with h1 | h3
    · exact absurd h1 hne
    · exact h3
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 a ha))
  have hp : (χ.toUnitHom g : ℂˣ) ^ k = 1 := by
    rw [← map_zpow, hk]
    exact Units.ext (by rw [MulChar.coe_toUnitHom]; exact hχa)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, k = 3 * m := by
    have hz : (3 : ℤ) ∣ k := by
      have h1 : (orderOf (χ.toUnitHom g) : ℤ) ∣ k :=
        (orderOf_dvd_iff_zpow_eq_one (x := χ.toUnitHom g)).mpr hp
      rwa [hord] at h1
    exact ⟨k / 3, (Int.mul_ediv_cancel' hz).symm⟩
  refine ⟨((g : Fˣ) ^ m : Fˣ), ?_⟩
  have h2 : ((g : Fˣ) ^ m : Fˣ) ^ 3 = (g : Fˣ) ^ (3 * m) := by
    simpa using (zpow_mul' g 3 m).symm
  rw [← Units.val_pow_eq_pow_val, h2, ← hm, hk, Units.val_mk0]

/-- **三次特征纤维恒等式**：`orderOf χ = 3` 时 `#{y : y³ = a} = 1 + χ a + (χ a)²`。 -/
theorem fiber_cube_char {χ : MulChar F ℂ} (hχ : orderOf χ = 3) (a : F) :
    (Nat.card {y : F | y ^ 3 = a} : ℂ) = 1 + χ a + (χ a) ^ 2 := by
  classical
  have h3 : (3 : ℕ) ∣ Fintype.card F - 1 := by
    have hd : orderOf χ ∣ Fintype.card F - 1 := MulChar.orderOf_dvd_card_sub_one F χ
    rwa [hχ] at hd
  have hL : (Nat.card {y : F | y ^ 3 = a} : ℂ) =
      if a = 0 then 1 else if ∃ y : F, y ^ 3 = a then 3 else 0 := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [if_pos rfl]
      have hs : {y : F | y ^ 3 = (0 : F)} = {0} := by
        ext y
        rw [Set.mem_setOf_eq, Set.mem_singleton_iff]
        exact ⟨fun hh => (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hh,
          fun hh => by rw [hh]; norm_num⟩
      rw [hs, Nat.card_eq_fintype_card]
      haveI : Unique {y // y ∈ ({0} : Set F)} :=
        ⟨⟨0, by simpa using (Set.mem_singleton_iff (0 : F)).mpr rfl⟩,
          fun x => Subtype.ext (Set.mem_singleton_iff.mp x.property)⟩
      rw [Fintype.card_unique, Nat.cast_one]
    · rw [if_neg ha]
      have hkey : (Nat.card {y : F | y ^ 3 = a} : ℂ) =
          (if ∃ y : Fˣ, (y : F) ^ 3 = a then (3 : ℂ) else 0) := by
        rw [Kummer.card_kummer_fiber h3 (by norm_num : (0 : ℕ) < 3) a, if_neg ha]
        push_cast
        by_cases hc : ∃ y : Fˣ, (y : F) ^ 3 = a
        · rw [if_pos hc]
        · rw [if_neg hc]
      rw [hkey]
      by_cases hc : ∃ y : Fˣ, (y : F) ^ 3 = a
      · rw [if_pos hc]
        obtain ⟨y, hy⟩ := hc
        rw [if_pos ⟨(y : F), hy⟩]
      · rw [if_neg hc, if_neg (fun ⟨y, hy⟩ =>
          hc ⟨Units.mk0 y (fun hh => ha (by rw [← hy, hh, pow_three, mul_zero, mul_zero])), hy⟩)]
  rw [hL]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [if_pos rfl, MulChar.map_zero χ]
    norm_num
  · rw [if_neg ha]
    by_cases hc : ∃ y : F, y ^ 3 = a
    · rw [if_pos hc]
      rw [apply_eq_one_of_cube hχ ha hc]
      norm_num
    · rw [if_neg hc]
      have hp3 : (χ a) ^ 3 = 1 := by
        have hpow : χ ^ 3 = 1 := by rw [← hχ]; exact pow_orderOf_eq_one χ
        have h1 := DFunLike.congr_fun hpow a
        rwa [MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0),
          MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)] at h1
      have hne' : χ a ≠ 1 := fun hh => hc (cube_of_apply_eq_one hχ ha hh)
      rw [(cubic_geom_sum (χ a) hp3).2 hne']

end Diagonal
end FormalDerivativeRiemann
