import FormalDerivativeParity.Problems.TripleSieveTwoClasses
import FormalDerivativeParity.Problems.MonicDegreeFintype

/-!
# 同时具有小因子筛除的三元组估计

`TripleSieveTwoClasses` 对任意有限筛组 `S` 给出精确计数。本模块取 `S` 为所有次数
不超过 `z` 的首一不可约模，把“小因子截断筛”写成可独立验收的定理。

* `smallIrred z`：所有次数 `≤ z` 的首一不可约多项式；
* `sum_smallIrred`：`∑_{L∈smallIrred z} deg L = ∑_{e≤z} e · I_3(e)`；
* `sum_smallIrred_le`：用 `e · I_3(e) ≤ 3^e` 得到总次数 `≤ 3^(z+1)`；
* `card_good_smallIrred_eq`：两半同时避开所有 `deg ≤ z` 的不可约因子的三元组数
  的精确值；
* `card_good_smallIrred_ge`：该数至少为 `3^(2h-1)`，且因 `∑ deg L ≤ h`，
  它是候选总数 `3^(3h-1)` 的显式正比例；
* `exists_cubeTriple_no_small_factors`：于是存在一个三元组，使
  `A³+XB³+X²C³` 与 `H³-(A³+XB³+X²C³)` 都没有次数 `≤ z` 的首一不可约因子。

这保证两半可以被筛得同时没有小因子；它不声称两半不可约——剩下的
`z < deg L ≤ h/2` 大因子尾项仍需新的相关性估计。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators Classical

/-- 所有次数不超过 `z` 的首一不可约多项式。 -/
noncomputable def smallIrred (z : ℕ) : Finset (ZMod 3)[X] := by
  classical
  exact (Finset.range (z + 1)).biUnion (fun e =>
    (Finset.univ.filter (fun p : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e} =>
      Irreducible p.1)).image Subtype.val)

/-- `smallIrred z` 的成员刻画。 -/
theorem mem_smallIrred {z : ℕ} {L : (ZMod 3)[X]} :
    L ∈ smallIrred z ↔ L.Monic ∧ Irreducible L ∧ L.natDegree ≤ z := by
  classical
  simp only [smallIrred]
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hL⟩
    rw [Finset.mem_image] at hL
    obtain ⟨p, hp, hpL⟩ := hL
    rw [Finset.mem_filter] at hp
    refine ⟨?_, ?_, ?_⟩
    · rw [← hpL]
      exact p.2.1
    · rw [← hpL]
      exact hp.2
    · rw [← hpL, p.2.2]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  · rintro ⟨hm, hi, hd⟩
    refine ⟨L.natDegree, Finset.mem_range.mpr (Nat.lt_succ_of_le hd), ?_⟩
    rw [Finset.mem_image]
    exact ⟨⟨L, hm, rfl⟩, by simp [hi], rfl⟩

/-- 小因子筛组的总次数等于 `∑_{e≤z} e · I_3(e)`。 -/
theorem sum_smallIrred (z : ℕ) :
    (∑ L ∈ smallIrred z, L.natDegree) = ∑ e ∈ Finset.range (z + 1), e * irredCount e := by
  classical
  simp only [smallIrred]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_image]
    · have hconst : ∀ p ∈ (Finset.univ.filter
          (fun p : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e} => Irreducible p.1)),
          p.1.natDegree = e := by
        intro p hp
        rw [Finset.mem_filter] at hp
        exact p.2.2
      have hsum : (∑ p ∈ (Finset.univ.filter
            (fun p : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e} => Irreducible p.1)),
            p.1.natDegree)
          = ∑ p ∈ (Finset.univ.filter
            (fun p : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = e} => Irreducible p.1)),
            e :=
        Finset.sum_congr rfl (fun p hp => hconst p hp)
      rw [hsum, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      congr 1
    · intro p _ q _ hpq
      exact Subtype.ext hpq
  · intro e _ e' _ hne
    refine Finset.disjoint_left.mpr ?_
    intro L hL hL'
    rw [Finset.mem_image] at hL hL'
    obtain ⟨p, hp, hpL⟩ := hL
    obtain ⟨q, hq, hqL⟩ := hL'
    rw [Finset.mem_filter] at hp hq
    have hval : (p : (ZMod 3)[X]) = (q : (ZMod 3)[X]) := hpL.trans hqL.symm
    apply hne
    calc e = p.1.natDegree := p.2.2.symm
      _ = q.1.natDegree := by rw [hval]
      _ = e' := q.2.2

/-- 几何级数上界：`∑_{e≤z} 3^e ≤ 3^(z+1)`。 -/
theorem sum_range_pow_three_le (z : ℕ) :
    (∑ e ∈ Finset.range (z + 1), 3 ^ e) ≤ 3 ^ (z + 1) := by
  induction z with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc (∑ e ∈ Finset.range (n + 1), 3 ^ e) + 3 ^ (n + 1)
          ≤ 3 ^ (n + 1) + 3 ^ (n + 1) := Nat.add_le_add_right ih _
        _ = 2 * 3 ^ (n + 1) := by ring
        _ ≤ 3 * 3 ^ (n + 1) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 3 ^ (n + 2) := by rw [pow_succ]; ring

/-- 小因子筛组的总次数不超过 `3^(z+1)`。 -/
theorem sum_smallIrred_le (z : ℕ) :
    (∑ L ∈ smallIrred z, L.natDegree) ≤ 3 ^ (z + 1) := by
  rw [sum_smallIrred]
  calc ∑ e ∈ Finset.range (z + 1), e * irredCount e
      ≤ ∑ e ∈ Finset.range (z + 1), 3 ^ e :=
        Finset.sum_le_sum (fun e _ => irredCount_mul_le e)
    _ ≤ 3 ^ (z + 1) := sum_range_pow_three_le z

/-- 小因子截断筛的精确计数。 -/
theorem card_good_smallIrred_eq {H : (ZMod 3)[X]} {h z : ℕ} (hh : 1 ≤ h)
    (hbound : (∑ L ∈ smallIrred z, L.natDegree) ≤ h) :
    Nat.card {p : CubeTriple h // ∀ L ∈ smallIrred z,
        ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p}
      = 3 ^ (3 * h - 1 - ∑ L ∈ smallIrred z, L.natDegree) *
          ∏ L ∈ smallIrred z, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)) :=
  card_good_cubeTriple_eq hh (fun L hL => (mem_smallIrred.mp hL).1)
    (fun L hL => (mem_smallIrred.mp hL).2.1) hbound

/-- 显式下界：截断筛后仍至少剩下 `3^(2h-1)` 个三元组。 -/
theorem card_good_smallIrred_ge {H : (ZMod 3)[X]} {h z : ℕ} (hh : 1 ≤ h)
    (hbound : (∑ L ∈ smallIrred z, L.natDegree) ≤ h) :
    3 ^ (2 * h - 1) ≤
      Nat.card {p : CubeTriple h // ∀ L ∈ smallIrred z,
        ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p} := by
  rw [card_good_smallIrred_eq hh hbound]
  have hP : 1 ≤ ∏ L ∈ smallIrred z,
      (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)) := by
    refine Finset.one_le_prod (fun L hL => ?_)
    have hdeg : 0 < L.natDegree := (mem_smallIrred.mp hL).2.1.natDegree_pos
    have h3 : 3 ≤ 3 ^ L.natDegree := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ L.natDegree := Nat.pow_le_pow_right (by norm_num) hdeg
    have hien : (if L ∣ H ^ 3 then 1 else 2) ≤ 2 := by
      by_cases h : L ∣ H ^ 3 <;> simp [h]
    omega
  calc 3 ^ (2 * h - 1)
      ≤ 3 ^ (3 * h - 1 - ∑ L ∈ smallIrred z, L.natDegree) := by
        apply Nat.pow_le_pow_right (by norm_num)
        omega
    _ = 3 ^ (3 * h - 1 - ∑ L ∈ smallIrred z, L.natDegree) * 1 := by rw [Nat.mul_one]
    _ ≤ 3 ^ (3 * h - 1 - ∑ L ∈ smallIrred z, L.natDegree) *
          ∏ L ∈ smallIrred z, (3 ^ L.natDegree - (if L ∣ H ^ 3 then 1 else 2)) :=
        Nat.mul_le_mul_left _ hP

/-- 存在两半同时没有 `deg ≤ z` 的首一不可约因子的三元组。 -/
theorem exists_cubeTriple_no_small_factors {H : (ZMod 3)[X]} {h z : ℕ} (hh : 1 ≤ h)
    (hbound : (∑ L ∈ smallIrred z, L.natDegree) ≤ h) :
    ∃ p : CubeTriple h,
      (∀ L : (ZMod 3)[X], L.Monic → Irreducible L → L.natDegree ≤ z →
        ¬ L ∣ cubeTriplePoly p) ∧
      (∀ L : (ZMod 3)[X], L.Monic → Irreducible L → L.natDegree ≤ z →
        ¬ L ∣ H ^ 3 - cubeTriplePoly p) := by
  have hpos : 0 < Nat.card {p : CubeTriple h // ∀ L ∈ smallIrred z,
      ¬ L ∣ cubeTriplePoly p ∧ ¬ L ∣ H ^ 3 - cubeTriplePoly p} :=
    lt_of_lt_of_le (Nat.pow_pos (by norm_num : (0 : ℕ) < 3))
      (card_good_smallIrred_ge hh hbound)
  obtain ⟨hne, _⟩ := Nat.card_pos_iff.mp hpos
  obtain ⟨p, hp⟩ := hne
  refine ⟨p, ?_, ?_⟩
  · intro L hm hi hd
    exact (hp L (mem_smallIrred.mpr ⟨hm, hi, hd⟩)).1
  · intro L hm hi hd
    exact (hp L (mem_smallIrred.mpr ⟨hm, hi, hd⟩)).2

/-- 取 `3^(z+1) ≤ h` 即可保证 CRT 预算：总模数次数不超过 `h`。 -/
theorem exists_cubeTriple_no_small_factors_of_pow {H : (ZMod 3)[X]} {h z : ℕ}
    (hh : 1 ≤ h) (hz : 3 ^ (z + 1) ≤ h) :
    ∃ p : CubeTriple h,
      (∀ L : (ZMod 3)[X], L.Monic → Irreducible L → L.natDegree ≤ z →
        ¬ L ∣ cubeTriplePoly p) ∧
      (∀ L : (ZMod 3)[X], L.Monic → Irreducible L → L.natDegree ≤ z →
        ¬ L ∣ H ^ 3 - cubeTriplePoly p) :=
  exists_cubeTriple_no_small_factors hh ((sum_smallIrred_le z).trans hz)

-- 公理审计
#print axioms mem_smallIrred
#print axioms sum_smallIrred
#print axioms sum_range_pow_three_le
#print axioms sum_smallIrred_le
#print axioms card_good_smallIrred_eq
#print axioms card_good_smallIrred_ge
#print axioms exists_cubeTriple_no_small_factors
#print axioms exists_cubeTriple_no_small_factors_of_pow

end FormalDerivativeParity
