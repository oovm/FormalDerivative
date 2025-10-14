import FormalDerivativeRiemann.DiagonalJacobi
import FormalDerivativeRiemann.KummerFiberCount
import FormalDerivativeRiemann.CubicQuarticChar
import Mathlib.Algebra.Ring.GeomSum

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般次幂的纤维恒等式与几何和（逻辑块 F3-a）

把 F2-c2/F2-c3 的 3 次、4 次纤维恒等式推广到任意次幂 `m`：

* `geom_sum_range_dichotomy`：`w^m = 1` 时 `Σ_{i<m} w^i` 为 `m`（`w = 1`）或 `0`；
* `apply_eq_one_of_pow` / `pow_of_apply_eq_one`：`orderOf χ = m` 时
  `χ a = 1 ⟺ a` 是 `m` 次幂（生成元离散对数，两个方向）；
* `fiber_pow_char`：`#{y : y^m = a} = Σ_{i<m} (χ a)^i`（含 `a = 0`）。

这是 F3-b（Fermat 族 `y^m = x^d − c` 的 Jacobi 展开）的纤维半边。
-/

namespace FormalDerivativeRiemann
namespace PowerFiber

open Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 阶 `m` 单位根（`≠ 1`）的几何和为零。 -/
theorem geom_sum_range_eq_zero {w : ℂ} {m : ℕ} (hm0 : 0 < m) (hw : w ^ m = 1)
    (hne : w ≠ 1) : (∑ i ∈ Finset.range m, w ^ i) = 0 := by
  have h := geom_sum_mul w m
  rw [hw, sub_self] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact h'
  · exact absurd (sub_eq_zero.mp h') hne

/-- `w = 1` 时的几何和。 -/
theorem geom_sum_range_eq_card (m : ℕ) :
    (∑ i ∈ Finset.range m, (1 : ℂ) ^ i) = (m : ℂ) := by
  simp

/-- **几何和二分**：`w^m = 1` 时 `w = 1` 给 `m`，否则给 `0`。 -/
theorem geom_sum_range_dichotomy {w : ℂ} {m : ℕ} (hm0 : 0 < m) (hw : w ^ m = 1) :
    (w = 1 → (∑ i ∈ Finset.range m, w ^ i) = (m : ℂ)) ∧
      (w ≠ 1 → (∑ i ∈ Finset.range m, w ^ i) = 0) := by
  constructor
  · intro h1
    rw [h1]
    exact geom_sum_range_eq_card m
  · exact geom_sum_range_eq_zero hm0 hw

/-- 非零的 `m` 次幂被阶 `m` 的特征映到 `1`。 -/
theorem apply_eq_one_of_pow {χ : MulChar F ℂ} {m : ℕ} (hm : orderOf χ = m) {a : F}
    (ha : a ≠ 0) (ha' : ∃ y : F, y ^ m = a) : χ a = 1 := by
  have hm0 : 0 < m := hm ▸ orderOf_pos χ
  obtain ⟨y, rfl⟩ := ha'
  have hy : y ≠ 0 := fun h => ha (by rw [h, zero_pow hm0.ne'])
  have hpow : χ ^ m = 1 := by rw [← hm]; exact pow_orderOf_eq_one χ
  have h1 : (χ y) ^ m = 1 := by
    have h2 := DFunLike.congr_fun hpow y
    rwa [MulChar.pow_apply' _ hm0.ne' y,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)] at h2
  exact (map_pow χ.toMonoidHom y m).trans h1

/-- `χ a = 1` 蕴涵 `a` 是 `m` 次幂（生成元离散对数）。 -/
theorem pow_of_apply_eq_one {χ : MulChar F ℂ} {m : ℕ} (hm : orderOf χ = m) {a : F}
    (h1 : χ a = 1) : ∃ y : F, y ^ m = a := by
  classical
  have hm0 : 0 < m := hm ▸ orderOf_pos χ
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha]; exact zero_pow hm0.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hpos : 0 < orderOf χ := orderOf_pos χ
  have hord : orderOf (χ.toUnitHom g) = m :=
    (Diagonal.orderOf_toUnitHom_eq_of_generator hpos hg).trans hm
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 a ha))
  have hp : (χ.toUnitHom g : ℂˣ) ^ k = 1 := by
    rw [← map_zpow, hk]
    exact Units.ext (by rw [MulChar.coe_toUnitHom]; exact h1)
  have hd : (m : ℤ) ∣ k := by
    have hz : (orderOf (χ.toUnitHom g) : ℤ) ∣ k :=
      (orderOf_dvd_iff_zpow_eq_one (x := χ.toUnitHom g)).mpr hp
    rwa [hord] at hz
  obtain ⟨j, hj⟩ : ∃ j : ℤ, k = m * j := ⟨k / m, (Int.mul_ediv_cancel' hd).symm⟩
  refine ⟨(g : F) ^ j, ?_⟩
  have h2 : ((g : Fˣ) ^ j : Fˣ) ^ m = (g : Fˣ) ^ (m * j) := by
    simpa using (zpow_mul' g m j).symm
  have h3 : ((g : Fˣ) ^ j : Fˣ) ^ m = Units.mk0 a ha := by
    rw [h2, ← hj, hk]
  have h4 := congrArg (fun u : Fˣ => (u : F)) h3
  simpa [Units.val_pow_eq_pow_val, Units.val_mk0] using h4

/-- **一般次幂纤维恒等式**：`orderOf χ = m` 时 `#{y : y^m = a} = Σ_{i<m} (χ a)^i`。 -/
theorem fiber_pow_char {χ : MulChar F ℂ} {m : ℕ} (hm : orderOf χ = m) (a : F) :
    (Nat.card {y : F | y ^ m = a} : ℂ) = ∑ i ∈ Finset.range m, (χ a) ^ i := by
  classical
  have hm0 : 0 < m := hm ▸ orderOf_pos χ
  have hdvd : m ∣ Fintype.card F - 1 := by
    rw [← hm]
    exact MulChar.orderOf_dvd_card_sub_one F χ
  rcases eq_or_ne a 0 with rfl | ha
  · have hset : {y : F | y ^ m = (0 : F)} = {0} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => (pow_eq_zero_iff hm0.ne').mp h,
        fun h => by rw [h]; exact zero_pow hm0.ne'⟩
    rw [hset, Nat.card_eq_fintype_card]
    haveI : Unique {y // y ∈ ({0} : Set F)} :=
      ⟨⟨0, by simpa using (Set.mem_singleton_iff (0 : F)).mpr rfl⟩,
        fun x => Subtype.ext (Set.mem_singleton_iff.mp x.property)⟩
    rw [Fintype.card_unique, Nat.cast_one, MulChar.map_zero χ]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hzero : ∀ i : ℕ, (0 : ℂ) ^ (i + 1) = 0 := fun i => zero_pow (Nat.succ_ne_zero i)
    simp [hzero]
  · rw [Kummer.card_kummer_fiber hdvd hm0 a, if_neg ha]
    have hpowa : (χ a) ^ m = 1 := by
      have hpow : χ ^ m = 1 := by rw [← hm]; exact pow_orderOf_eq_one χ
      have h2 := DFunLike.congr_fun hpow a
      rwa [MulChar.pow_apply' _ hm0.ne' a,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)] at h2
    by_cases hex : ∃ b : Fˣ, (b : F) ^ m = a
    · rw [if_pos hex]
      have h1 : χ a = 1 := by
        obtain ⟨b, hb⟩ := hex
        exact apply_eq_one_of_pow hm ha ⟨(b : F), hb⟩
      rw [h1]
      exact (geom_sum_range_eq_card m).symm
    · rw [if_neg hex]
      have hne' : χ a ≠ 1 := by
        intro h1
        obtain ⟨y, hy⟩ := pow_of_apply_eq_one hm h1
        have hy0 : y ≠ 0 := fun h => ha (by rw [← hy, h, zero_pow hm0.ne'])
        exact hex ⟨Units.mk0 y hy0, by rw [Units.val_mk0]; exact hy⟩
      rw [geom_sum_range_eq_zero hm0 hpowa hne']
      norm_num

end PowerFiber
end FormalDerivativeRiemann
