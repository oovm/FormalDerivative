import FormalDerivativeRiemann.DiagonalFiber
import Mathlib.NumberTheory.JacobiSum.Basic

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = x⁴ − 1` 的 Jacobi 展开（逻辑块 F2-c3）

`χ` 为 3 阶特征、`ψ` 为 4 阶特征（即 `12 ∣ q−1` 场景）时：

`Σ_x χ(1 − x⁴) = Σ_{1 ≤ i ≤ 3} J(ψ^i, χ)`

证明链：按 `v = x⁴` 分组 → 四次纤维恒等式
`#{y : y⁴ = v} = Σ_{i<4} (ψ v)^i`（几何和二分 + 生成元离散对数）→
`i = 0` 项为 `Σ_v χ(1−v) = Σ_w χ(w) = 0`（非平凡特征正交）→
`i ≥ 1` 项 `(ψ v)^i = (ψ^i) v` 恰是 mathlib 的 `jacobiSum (ψ^i) χ`。

下一块（F2-c4）对右边三项用 `norm_jacobiSum` 得 `‖·‖ ≤ 3√q`。
-/

namespace FormalDerivativeRiemann
namespace Diagonal

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **四次单位根的几何和**：`w⁴ = 1` 时，`w = 1` 给 `4`，`w ≠ 1` 给 `0`。 -/
theorem quartic_geom_sum (w : ℂ) (h4 : w ^ 4 = 1) :
    (w = 1 → 1 + w + w ^ 2 + w ^ 3 = 4) ∧ (w ≠ 1 → 1 + w + w ^ 2 + w ^ 3 = 0) := by
  constructor
  · intro hw
    rw [hw]
    norm_num
  · intro hw
    have hfac : (w - 1) * (1 + w + w ^ 2 + w ^ 3) = 0 := by
      have h : w ^ 4 - 1 = (w - 1) * (1 + w + w ^ 2 + w ^ 3) := by ring
      rw [← h, h4, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hw
    · exact h

/-- 特征的阶等于它在 `Fˣ` 生成元取值处的阶。 -/
theorem orderOf_toUnitHom_eq_of_generator {χ : MulChar F ℂ} (hχ : 0 < orderOf χ)
    {g : Fˣ} (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    orderOf (χ.toUnitHom g) = orderOf χ := by
  classical
  have hd1 : orderOf (χ.toUnitHom g) ∣ orderOf χ := by
    refine orderOf_dvd_of_pow_eq_one ?_
    have hpow : χ ^ orderOf χ = 1 := pow_orderOf_eq_one χ
    have h1 := DFunLike.congr_fun hpow (g : F)
    rw [MulChar.pow_apply' _ (Nat.ne_of_gt hχ) (g : F),
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (Units.ne_zero g))] at h1
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, h1, Units.val_one])
  have hm0 : orderOf (χ.toUnitHom g) ≠ 0 := by
    intro hm
    rw [hm] at hd1
    exact Nat.ne_of_gt hχ (Nat.eq_zero_of_zero_dvd hd1)
  have hd2 : orderOf χ ∣ orderOf (χ.toUnitHom g) := by
    refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    ext x
    rw [MulChar.pow_apply' _ hm0 (x : F), MulChar.one_apply_coe x]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hχx : χ (x : F) = (χ (g : F)) ^ k := by
      rw [← MulChar.coe_toUnitHom, ← hk, map_zpow, Units.val_zpow_eq_zpow_val,
        MulChar.coe_toUnitHom]
    have hw : (χ (g : F)) ^ (orderOf (χ.toUnitHom g) : ℤ) = 1 := by
      rw [← MulChar.coe_toUnitHom, ← Units.val_zpow_eq_zpow_val, zpow_natCast,
        pow_orderOf_eq_one, Units.val_one]
    rw [hχx, ← zpow_natCast, zpow_comm, hw, one_zpow]
  exact Nat.dvd_antisymm hd1 hd2

/-- **四次纤维恒等式**：`orderOf ψ = 4` 时 `#{y : y⁴ = v} = Σ_{i<4} (ψ v)^i`。 -/
theorem fiber_fourth_char {ψ : MulChar F ℂ} (hψ : orderOf ψ = 4) (v : F) :
    ((Finset.univ.filter (fun y : F => y ^ 4 = v)).card : ℂ) =
      ∑ i ∈ Finset.range 4, (ψ v) ^ i := by
  classical
  have h4 : (4 : ℕ) ∣ Fintype.card F - 1 := by
    have hd : orderOf ψ ∣ Fintype.card F - 1 := MulChar.orderOf_dvd_card_sub_one F ψ
    rwa [hψ] at hd
  have hcard : (Finset.univ.filter (fun y : F => y ^ 4 = v)).card =
      Nat.card {y : F | y ^ 4 = v} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x, by
        simpa only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] using x.property⟩,
      fun x => ⟨x, by
        simpa only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] using x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [hcard, Kummer.card_kummer_fiber h4 (by norm_num : (0 : ℕ) < 4) v]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [if_pos rfl, MulChar.map_zero ψ]
    norm_num
  · rw [if_neg hv]
    have hpow : ψ ^ 4 = 1 := by rw [← hψ]; exact pow_orderOf_eq_one ψ
    have hw4 : (ψ v) ^ 4 = 1 := by
      have h1 := DFunLike.congr_fun hpow v
      rwa [MulChar.pow_apply' _ (by norm_num : (4 : ℕ) ≠ 0),
        MulChar.one_apply (isUnit_iff_ne_zero.mpr hv)] at h1
    have hsum : (∑ i ∈ Finset.range 4, (ψ v) ^ i) =
        (if ψ v = 1 then (4 : ℂ) else 0) := by
      have hexp : (∑ i ∈ Finset.range 4, (ψ v) ^ i) =
          1 + ψ v + (ψ v) ^ 2 + (ψ v) ^ 3 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ]
        norm_num
      rcases eq_or_ne (ψ v) 1 with h | h
      · rw [hexp, if_pos h, h]
        norm_num
      · rw [hexp, if_neg h]
        exact (quartic_geom_sum (ψ v) hw4).2 h
    have hiff : (∃ b : Fˣ, (b : F) ^ 4 = v) ↔ ψ v = 1 := by
      constructor
      · intro ⟨b, hb⟩
        have hpow : ψ ^ 4 = 1 := by rw [← hψ]; exact pow_orderOf_eq_one ψ
        have h1 : (ψ (b : F)) ^ 4 = 1 := by
          have h2 := DFunLike.congr_fun hpow (b : F)
          rwa [MulChar.pow_apply' _ (by norm_num : (4 : ℕ) ≠ 0),
            MulChar.one_apply (isUnit_iff_ne_zero.mpr (Units.ne_zero b))] at h2
        rw [← hb]
        exact (map_pow ψ.toMonoidHom (b : F) 4).trans h1
      · intro h1
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
        have hord : orderOf (ψ.toUnitHom g) = 4 :=
          (orderOf_toUnitHom_eq_of_generator (by rw [hψ]; norm_num) hg).trans hψ
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 v hv))
        have hp : (ψ.toUnitHom g : ℂˣ) ^ k = 1 := by
          rw [← map_zpow, hk]
          exact Units.ext (by rw [MulChar.coe_toUnitHom]; exact h1)
        have hd : (4 : ℤ) ∣ k := by
          have hz : (orderOf (ψ.toUnitHom g) : ℤ) ∣ k :=
            (orderOf_dvd_iff_zpow_eq_one (x := ψ.toUnitHom g)).mpr hp
          rwa [hord] at hz
        obtain ⟨m, hm⟩ : ∃ m : ℤ, k = 4 * m := ⟨k / 4, (Int.mul_ediv_cancel' hd).symm⟩
        exact ⟨(g : Fˣ) ^ m, by
          have h2 : ((g : Fˣ) ^ m : Fˣ) ^ 4 = (g : Fˣ) ^ (4 * m) := by
            simpa using (zpow_mul' g 4 m).symm
          rw [← Units.val_pow_eq_pow_val, h2, ← hm, hk, Units.val_mk0]⟩
    rw [hsum]
    push_cast
    by_cases hbe : ∃ b : Fˣ, (b : F) ^ 4 = v
    · rw [if_pos hbe, if_pos (hiff.mp hbe)]
    · rw [if_neg hbe, if_neg (fun hh => hbe (hiff.mpr hh))]

/-- `Σ_x χ(1 − x⁴) = Σ_{1 ≤ i ≤ 3} J(ψ^i, χ)`。 -/
theorem sum_cubic_fourth_jacobi {χ ψ : MulChar F ℂ} (hχ : orderOf χ = 3)
    (hψ : orderOf ψ = 4) :
    ∑ x : F, χ (1 - x ^ 4) = ∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) χ := by
  classical
  have hne : χ ≠ 1 := ne_one_of_orderOf_eq_three hχ
  calc (∑ x : F, χ (1 - x ^ 4))
      _ = ∑ x : F, ∑ v : F, if v = x ^ 4 then χ (1 - v) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      _ = ∑ v : F, ∑ x : F, if v = x ^ 4 then χ (1 - v) else 0 := Finset.sum_comm
      _ = ∑ v : F, (∑ x : F, if v = x ^ 4 then (1 : ℂ) else 0) * χ (1 - v) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hvx : v = x ^ 4
        · rw [if_pos hvx, if_pos hvx, one_mul]
        · rw [if_neg hvx, if_neg hvx, zero_mul]
      _ = ∑ v : F, ((Finset.univ.filter (fun y : F => y ^ 4 = v)).card : ℂ) * χ (1 - v) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        congr 1
        rw [show (∑ x : F, if v = x ^ 4 then (1 : ℂ) else 0) =
            ∑ x : F, if x ^ 4 = v then (1 : ℂ) else 0 from
              Finset.sum_congr rfl (fun x _ => by
                by_cases hvx : x ^ 4 = v
                · rw [if_pos hvx.symm, if_pos hvx]
                · rw [if_neg (fun h => hvx h.symm), if_neg hvx])]
        rw [← Finset.sum_filter (p := fun x : F => x ^ 4 = v),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ v : F, (∑ i ∈ Finset.range 4, (ψ v) ^ i) * χ (1 - v) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [fiber_fourth_char hψ v]
      _ = ∑ i ∈ Finset.range 4, ∑ v : F, (ψ v) ^ i * χ (1 - v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
      _ = ∑ i ∈ Finset.Icc 1 3, ∑ v : F, (ψ v) ^ i * χ (1 - v) := by
        have hse : Finset.Icc 1 3 = Finset.erase (Finset.range 4) 0 := by decide
        have hsplit : (∑ i ∈ Finset.range 4, ∑ v : F, (ψ v) ^ i * χ (1 - v)) =
            (∑ v : F, (ψ v) ^ 0 * χ (1 - v)) +
              ∑ i ∈ Finset.Icc 1 3, ∑ v : F, (ψ v) ^ i * χ (1 - v) := by
          rw [← Finset.sum_erase_add (Finset.range 4)
            (fun i => ∑ v : F, (ψ v) ^ i * χ (1 - v))
            (by decide : (0 : ℕ) ∈ Finset.range 4), add_comm, ← hse]
        rw [hsplit]
        have h0 : (∑ v : F, (ψ v) ^ 0 * χ (1 - v)) = 0 := by
          have h1 : (∑ v : F, (ψ v) ^ 0 * χ (1 - v)) = ∑ v : F, χ (1 - v) := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [pow_zero, one_mul]
          rw [h1]
          let key : Equiv F F :=
            ⟨fun v => 1 - v, fun w => 1 - w, fun v => by ring, fun w => by ring⟩
          have hcoe : ∀ v : F, key v = 1 - v := fun v => rfl
          have h2 : (∑ v : F, χ (1 - v)) = ∑ w : F, χ w := by
            calc (∑ v : F, χ (1 - v)) = ∑ v : F, χ (key v) :=
                  Finset.sum_congr rfl (fun v _ => by rw [hcoe v])
              _ = ∑ w : F, χ w := key.sum_comp (fun w => χ w)
          rw [h2, MulChar.sum_eq_zero_of_ne_one hne]
        rw [h0, zero_add]
      _ = ∑ i ∈ Finset.Icc 1 3, jacobiSum (ψ ^ i) χ := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [jacobiSum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        have hi0 : (i : ℕ) ≠ 0 := by
          rw [Finset.mem_Icc] at hi
          exact Nat.ne_of_gt hi.1
        rw [MulChar.pow_apply' ψ hi0 v]

end Diagonal
end FormalDerivativeRiemann
