import FormalDerivativeRiemann.BombieriStepanov

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 奇次数超椭圆模型的极点阶算术

`BombieriStepanov` 的 `CFunc f = A + yB` 模型对任意 `f` 都有定义，但极点阶
算术写死了 `deg f = 3`（genus 1）。本文件把它推广到奇数次数
`d = 2g+1`：

* `natDegree_f_mul_sq_gen`：`deg(f·B²) = d + 2·deg B`；
* `normPoly_eq_zero_iff_gen`：`d` 为奇数时 `A² - fB² = 0 ⇒ A = B = 0`
  （奇偶次数论证）；
* `natDegree_normPoly_le_gen`：`deg(A² - fB²) ≤ max (2deg A) (2deg B + d)`；
* `poleOrder_le_of_deg_le_gen`、`two_mul_natDegree_le_poleOrder_gen`、
  `natDegree_B_add_le_poleOrder_gen`：极点阶与分量次数的双向读数；
* `poleOrder_add_le_gen`、`poleOrder_add_of_gt_gen`：加法上界与严格支配。

这些是 Bombieri 构造在超椭圆曲线 `y²=f(x)`（任意亏格 `g=(d-1)/2`）上的
全部次数输入。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

namespace CFunc

variable {F : Type*} [Field F] {f : F[X]} {d : ℕ}

/-- `f·B²` 的次数恰为 `d + 2·deg B`（`deg f = d`、`f ≠ 0`、`B ≠ 0`）。 -/
theorem natDegree_f_mul_sq_gen (hdeg : f.natDegree = d) (hf : f ≠ 0) {B : F[X]}
    (hB : B ≠ 0) : (f * B ^ 2).natDegree = d + 2 * B.natDegree := by
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
  rw [Polynomial.natDegree_mul hf hB2, natDegree_sq, hdeg]

/-- **范数为零当且仅当函数为零**（`d` 为奇数）。 -/
theorem normPoly_eq_zero_iff_gen (hdeg : f.natDegree = d) (hodd : Odd d)
    (u : CFunc f) : normPoly u = 0 ↔ u.A = 0 ∧ u.B = 0 := by
  constructor
  · intro h
    have hsq : u.A ^ 2 = f * u.B ^ 2 := sub_eq_zero.mp h
    by_cases hB : u.B = 0
    · have hsq' : u.A ^ 2 = 0 := by simpa [hB] using hsq
      exact ⟨(pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hsq', hB⟩
    · have hf : f ≠ 0 := by
        rintro rfl
        rw [Polynomial.natDegree_zero] at hdeg
        obtain ⟨k, hk⟩ := hodd
        omega
      have hA : u.A ≠ 0 := by
        intro hA
        rw [hA, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
        have hB2 : u.B ^ 2 ≠ 0 := pow_ne_zero 2 hB
        exact (mul_ne_zero hf hB2) hsq.symm
      have h1 : (u.A ^ 2).natDegree = 2 * u.A.natDegree := natDegree_sq u.A
      have h2 : (f * u.B ^ 2).natDegree = d + 2 * u.B.natDegree :=
        natDegree_f_mul_sq_gen hdeg hf hB
      have heq : 2 * u.A.natDegree = d + 2 * u.B.natDegree := by
        rw [← h1, hsq, h2]
      obtain ⟨k, hk⟩ := hodd
      omega
  · rintro ⟨hA, hB⟩
    simp [normPoly, hA, hB]

/-- 范数次数上界：`≤ max (2·deg A) (2·deg B + d)`。 -/
theorem natDegree_normPoly_le_gen (hdeg : f.natDegree = d) (u : CFunc f) :
    (normPoly u).natDegree ≤ max (2 * u.A.natDegree) (2 * u.B.natDegree + d) := by
  have h1 : (u.A ^ 2).natDegree ≤ 2 * u.A.natDegree := natDegree_pow_le
  have h2 : (f * u.B ^ 2).natDegree ≤ d + 2 * u.B.natDegree := by
    calc (f * u.B ^ 2).natDegree ≤ f.natDegree + (u.B ^ 2).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ d + (2 * u.B.natDegree) := by
          have := natDegree_pow_le (p := u.B) (n := 2)
          omega
  have hmain : (normPoly u).natDegree
      ≤ max (u.A ^ 2).natDegree (f * u.B ^ 2).natDegree :=
    Polynomial.natDegree_sub_le _ _
  exact hmain.trans (max_le_max h1 (by omega))

/-- 若分量次数满足界，则极点阶不超过 `n`。 -/
theorem poleOrder_le_of_deg_le_gen (hdeg : f.natDegree = d) {n : ℕ} {u : CFunc f}
    (hA : 2 * u.A.natDegree ≤ n) (hB : 2 * u.B.natDegree + d ≤ n) :
    poleOrder u ≤ n :=
  (natDegree_normPoly_le_gen hdeg u).trans (max_le hA hB)

/-- `2·deg A ≤ poleOrder`（`d` 为奇数）。 -/
theorem two_mul_natDegree_le_poleOrder_gen (hdeg : f.natDegree = d) (hodd : Odd d)
    (u : CFunc f) : 2 * u.A.natDegree ≤ poleOrder u := by
  by_cases hA : u.A = 0
  · simp [hA]
  · by_cases hB : u.B = 0
    · have hnorm : normPoly u = u.A ^ 2 := by simp [normPoly, hB]
      rw [poleOrder, hnorm, natDegree_sq]
    · have hf : f ≠ 0 := by
        rintro rfl
        rw [Polynomial.natDegree_zero] at hdeg
        obtain ⟨k, hk⟩ := hodd
        omega
      have h1 : (u.A ^ 2).natDegree = 2 * u.A.natDegree := natDegree_sq u.A
      have h2 : (f * u.B ^ 2).natDegree = d + 2 * u.B.natDegree :=
        natDegree_f_mul_sq_gen hdeg hf hB
      have hne : (u.A ^ 2).natDegree ≠ (f * u.B ^ 2).natDegree := by
        rw [h1, h2]
        obtain ⟨k, hk⟩ := hodd
        omega
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · rw [poleOrder, normPoly,
          Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, h2]
        omega
      · rw [poleOrder, normPoly,
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt, h1]

/-- `B ≠ 0` 时 `2·deg B + d ≤ poleOrder`（`d` 为奇数）。 -/
theorem natDegree_B_add_le_poleOrder_gen (hdeg : f.natDegree = d) (hodd : Odd d)
    {u : CFunc f} (hB : u.B ≠ 0) : 2 * u.B.natDegree + d ≤ poleOrder u := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hdeg
    obtain ⟨k, hk⟩ := hodd
    omega
  have h2 : (f * u.B ^ 2).natDegree = d + 2 * u.B.natDegree :=
    natDegree_f_mul_sq_gen hdeg hf hB
  by_cases hA : u.A = 0
  · have hnorm : normPoly u = -(f * u.B ^ 2) := by
      simp [normPoly, hA]
    rw [poleOrder, hnorm, Polynomial.natDegree_neg, h2]
    omega
  · have h1 : (u.A ^ 2).natDegree = 2 * u.A.natDegree := natDegree_sq u.A
    have hne : (u.A ^ 2).natDegree ≠ (f * u.B ^ 2).natDegree := by
      rw [h1, h2]
      obtain ⟨k, hk⟩ := hodd
      omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [poleOrder, normPoly,
        Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, h2]
      omega
    · rw [poleOrder, normPoly,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt, h1]
      omega

/-- **极点阶的加法上界**（`d` 为奇数）：
`poleOrder(u+v) ≤ max (poleOrder u) (poleOrder v)`。 -/
theorem poleOrder_add_le_gen (hdeg : f.natDegree = d) (hodd : Odd d) (u v : CFunc f) :
    poleOrder (add u v) ≤ max (poleOrder u) (poleOrder v) := by
  set M := max (poleOrder u) (poleOrder v) with hM
  have h1 : (normPoly u).natDegree ≤ M := le_max_left _ _
  have h2 : (normPoly v).natDegree ≤ M := le_max_right _ _
  have htwo : (2 : F[X]) = C 2 := (Polynomial.C_ofNat 2).symm
  have h3 : (2 * (u.A * v.A)).natDegree ≤ M := by
    rw [htwo]
    refine (Polynomial.natDegree_C_mul_le (2 : F) (u.A * v.A)).trans ?_
    have hAu := two_mul_natDegree_le_poleOrder_gen hdeg hodd u
    have hAv := two_mul_natDegree_le_poleOrder_gen hdeg hodd v
    have hmul := Polynomial.natDegree_mul_le (p := u.A) (q := v.A)
    omega
  have h4 : (2 * (f * u.B * v.B)).natDegree ≤ M := by
    by_cases huB : u.B = 0
    · simp [huB]
    · by_cases hvB : v.B = 0
      · simp [hvB]
      · rw [htwo]
        refine (Polynomial.natDegree_C_mul_le (2 : F) (f * u.B * v.B)).trans ?_
        have hbu := natDegree_B_add_le_poleOrder_gen hdeg hodd huB
        have hbv := natDegree_B_add_le_poleOrder_gen hdeg hodd hvB
        have hmul : (f * u.B * v.B).natDegree
            ≤ f.natDegree + u.B.natDegree + v.B.natDegree := by
          calc (f * u.B * v.B).natDegree
              ≤ (f * u.B).natDegree + v.B.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (f.natDegree + u.B.natDegree) + v.B.natDegree := by
                have := Polynomial.natDegree_mul_le (p := f) (q := u.B)
                omega
        omega
  have hXY : (2 * (u.A * v.A) - 2 * (f * u.B * v.B)).natDegree ≤ M :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le h3 h4)
  have h5 : (normPoly u + normPoly v).natDegree ≤ M :=
    (Polynomial.natDegree_add_le (p := normPoly u) (q := normPoly v)).trans
      (max_le h1 h2)
  have h6 : (normPoly u + normPoly v
        + (2 * (u.A * v.A) - 2 * (f * u.B * v.B))).natDegree ≤ M :=
    (Polynomial.natDegree_add_le (p := normPoly u + normPoly v)
      (q := 2 * (u.A * v.A) - 2 * (f * u.B * v.B))).trans (max_le h5 hXY)
  rw [poleOrder, normPoly_add]
  exact h6

/-- **严格支配**（`d` 为奇数）：`poleOrder v < poleOrder u` 时
`poleOrder(u+v) = poleOrder u`。 -/
theorem poleOrder_add_of_gt_gen (hdeg : f.natDegree = d) (hodd : Odd d) {u v : CFunc f}
    (hnu : normPoly u ≠ 0) (h : poleOrder v < poleOrder u) :
    poleOrder (add u v) = poleOrder u := by
  have htwo : (2 : F[X]) = C 2 := (Polynomial.C_ofNat 2).symm
  have hAu := two_mul_natDegree_le_poleOrder_gen hdeg hodd u
  have hAv := two_mul_natDegree_le_poleOrder_gen hdeg hodd v
  have hR1 : (normPoly v).natDegree < poleOrder u := h
  have h3 : (2 * (u.A * v.A)).natDegree < poleOrder u := by
    rw [htwo]
    have hle : (C 2 * (u.A * v.A)).natDegree ≤ (u.A * v.A).natDegree :=
      Polynomial.natDegree_C_mul_le (2 : F) (u.A * v.A)
    have hlt : (u.A * v.A).natDegree < poleOrder u := by
      have hmul := Polynomial.natDegree_mul_le (p := u.A) (q := v.A)
      omega
    omega
  have h4 : (2 * (f * u.B * v.B)).natDegree < poleOrder u := by
    by_cases huB : u.B = 0
    · simp [huB]
      omega
    · by_cases hvB : v.B = 0
      · simp [hvB]
        omega
      · rw [htwo]
        have hle : (C 2 * (f * u.B * v.B)).natDegree
            ≤ (f * u.B * v.B).natDegree :=
          Polynomial.natDegree_C_mul_le (2 : F) (f * u.B * v.B)
        have hbu := natDegree_B_add_le_poleOrder_gen hdeg hodd huB
        have hbv := natDegree_B_add_le_poleOrder_gen hdeg hodd hvB
        have hmul : (f * u.B * v.B).natDegree
            ≤ f.natDegree + u.B.natDegree + v.B.natDegree := by
          calc (f * u.B * v.B).natDegree
              ≤ (f * u.B).natDegree + v.B.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (f.natDegree + u.B.natDegree) + v.B.natDegree := by
                have := Polynomial.natDegree_mul_le (p := f) (q := u.B)
                omega
        omega
  have hXY : (2 * (u.A * v.A) - 2 * (f * u.B * v.B)).natDegree < poleOrder u :=
    (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h3 h4)
  have h5 : (normPoly v + (2 * (u.A * v.A) - 2 * (f * u.B * v.B))).natDegree
      < poleOrder u :=
    (Polynomial.natDegree_add_le (p := normPoly v)
      (q := 2 * (u.A * v.A) - 2 * (f * u.B * v.B))).trans_lt (max_lt hR1 hXY)
  have hsum : normPoly (add u v) = normPoly u
      + (normPoly v + (2 * (u.A * v.A) - 2 * (f * u.B * v.B))) := by
    rw [normPoly_add]
    ring
  unfold poleOrder
  rw [hsum, Polynomial.natDegree_add_eq_left_of_natDegree_lt h5]

/-- **和的极点阶上界**（任意奇数次数）。 -/
theorem poleOrder_sum_le_of_forall_le_gen (hdeg : f.natDegree = d) (hodd : Odd d)
    {ι : Type*} (s : Finset ι) (u : ι → CFunc f) {M : ℕ}
    (h : ∀ i ∈ s, poleOrder (u i) ≤ M) :
    poleOrder (∑ i ∈ s, u i) ≤ M := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp [poleOrder, normPoly]
  | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      have h1 : poleOrder (u a) ≤ M := h a (by simp)
      have h2 : poleOrder (∑ i ∈ s, u i) ≤ M := ih (fun i hi => h i (by simp [hi]))
      exact (poleOrder_add_le_gen hdeg hodd (u a) (∑ i ∈ s, u i)).trans (max_le h1 h2)

/-- **严格支配的有限和**（任意奇数次数）：除 `i₀` 外各项极点阶严格更小，
且 `i₀` 项范数非零，则和的极点阶等于 `i₀` 项。 -/
theorem poleOrder_sum_eq_of_dominant_gen (hdeg : f.natDegree = d) (hodd : Odd d)
    {ι : Type*} (s : Finset ι) (u : ι → CFunc f) {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hn : normPoly (u i₀) ≠ 0)
    (h : ∀ i ∈ s, i ≠ i₀ → poleOrder (u i) < poleOrder (u i₀)) :
    poleOrder (∑ i ∈ s, u i) = poleOrder (u i₀) := by
  classical
  revert hi₀ hn h
  induction s using Finset.induction_on with
  | empty =>
      intro hi₀ _ _
      simp at hi₀
  | insert a s ha ih =>
      intro hi₀ hn h
      rw [Finset.sum_insert ha]
      by_cases hai : a = i₀
      · subst hai
        by_cases hs : s = ∅
        · subst hs
          simp
        · have hpos : 0 < poleOrder (u a) := by
            obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
            have hlt := h i (by simp [hi]) (by rintro rfl; exact ha hi)
            omega
          have hT : poleOrder (∑ i ∈ s, u i) < poleOrder (u a) := by
            have hle : poleOrder (∑ i ∈ s, u i) ≤ poleOrder (u a) - 1 := by
              refine poleOrder_sum_le_of_forall_le_gen hdeg hodd s u (M := poleOrder (u a) - 1) ?_
              intro i hi
              have hlt := h i (by simp [hi]) (by rintro rfl; exact ha hi)
              omega
            omega
          exact poleOrder_add_of_gt_gen hdeg hodd hn hT
      · have hi₀s : i₀ ∈ s := by
          rcases Finset.mem_insert.mp hi₀ with h' | h'
          · exact absurd h'.symm hai
          · exact h'
        have ih' := ih hi₀s hn (fun i hi hii => h i (by simp [hi]) hii)
        have hT_eq : poleOrder (∑ i ∈ s, u i) = poleOrder (u i₀) := ih'
        have hdom : poleOrder (u a) < poleOrder (∑ i ∈ s, u i) := by
          rw [hT_eq]
          exact h a (by simp) hai
        have hnT : normPoly (∑ i ∈ s, u i) ≠ 0 := by
          intro hzero
          have hz : (∑ i ∈ s, u i) = 0 := by
            obtain ⟨hA0, hB0⟩ := (normPoly_eq_zero_iff_gen hdeg hodd (∑ i ∈ s, u i)).mp hzero
            apply ext
            · rw [hA0]; simp
            · rw [hB0]; simp
          rw [hz] at hT_eq
          have h0 : poleOrder (0 : CFunc f) = 0 := by simp [poleOrder, normPoly]
          rw [h0] at hT_eq
          have hlt := h a (by simp) hai
          omega
        have hsum : poleOrder ((∑ i ∈ s, u i) + u a) = poleOrder (∑ i ∈ s, u i) :=
          poleOrder_add_of_gt_gen hdeg hodd hnT hdom
        rw [add_comm, hsum, hT_eq]

/-! ## 范数零点计数（任意次数）

`BombieriStepanov` 中的计数引理写死了 `deg f = 3`，但证明中并未用到该假设。
这里给出不依赖次数的版本，供任意亏格使用。 -/

section CountingGen

variable [Fintype F]

/-- **纤维零点数不超过范数根重数**（任意次数）。 -/
theorem fiberZeros_card_le_rootMultiplicity_gen {u : CFunc f} (hu : normPoly u ≠ 0)
    (x : F) : (fiberZeros u x).card ≤ (normPoly u).rootMultiplicity x := by
  classical
  by_cases hB : u.B.eval x = 0
  · -- `B(x)=0`：任一消失点迫使 `A(x)=0`，故 `(X-x)² | N`
    by_cases hcard : (fiberZeros u x).card = 0
    · rw [hcard]
      exact Nat.zero_le _
    · have hpos : 0 < (fiberZeros u x).card := Nat.pos_of_ne_zero hcard
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      rw [fiberZeros, Finset.mem_filter] at hy
      have hyA : u.A.eval x = 0 := by
        have h := hy.2.2
        unfold eval at h
        rw [hB, mul_zero, add_zero] at h
        exact h
      have hdvdA : (X - C x) ∣ u.A := by
        rw [Polynomial.dvd_iff_isRoot]
        exact hyA
      have hdvdB : (X - C x) ∣ u.B := by
        rw [Polynomial.dvd_iff_isRoot]
        exact hB
      obtain ⟨A', hA'⟩ := hdvdA
      obtain ⟨B', hB'⟩ := hdvdB
      have hdvdN : (X - C x) ^ 2 ∣ normPoly u := by
        refine ⟨A' ^ 2 - f * B' ^ 2, ?_⟩
        unfold normPoly
        rw [hA', hB']
        ring
      have h2 : 2 ≤ (normPoly u).rootMultiplicity x :=
        (Polynomial.le_rootMultiplicity_iff hu).mpr hdvdN
      exact (fiberZeros_card_le_two u x).trans h2
  · -- `B(x)≠0`：线性方程至多一个解
    have hcard1 : (fiberZeros u x).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y hy z hz
      rw [fiberZeros, Finset.mem_filter] at hy hz
      have hy' : u.A.eval x + y * u.B.eval x = 0 := hy.2.2
      have hz' : u.A.eval x + z * u.B.eval x = 0 := hz.2.2
      have hdiff : (y - z) * u.B.eval x = 0 := by
        linear_combination hy' - hz'
      rcases mul_eq_zero.mp hdiff with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hB
    rcases Nat.eq_zero_or_pos (fiberZeros u x).card with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · have h1 : 1 ≤ (normPoly u).rootMultiplicity x := by
        have hpos' : 0 < (normPoly u).rootMultiplicity x := by
          rw [Polynomial.rootMultiplicity_pos hu]
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          rw [fiberZeros, Finset.mem_filter] at hy
          rw [Polynomial.IsRoot, eval_normPoly_eq hy.2.1]
          rw [hy.2.2, zero_mul]
        omega
      exact hcard1.trans h1

/-- **零点计数主引理**（任意次数）：消失点数不超过范数的次数。 -/
theorem vanishCount_le_natDegree_gen {u : CFunc f} (hu : normPoly u ≠ 0) :
    vanishCount u ≤ (normPoly u).natDegree := by
  classical
  have h1 : vanishCount u ≤ ∑ x : F, (normPoly u).rootMultiplicity x := by
    refine Finset.sum_le_sum fun x _ => ?_
    exact fiberZeros_card_le_rootMultiplicity_gen hu x
  have h2 : (∑ x : F, (normPoly u).rootMultiplicity x) = (normPoly u).roots.card := by
    rw [Finset.sum_congr rfl (fun x _ => (Polynomial.count_roots (normPoly u)).symm)]
    exact Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)
  have h3 : (normPoly u).roots.card ≤ (normPoly u).natDegree := Polynomial.card_roots' _
  omega

end CountingGen

end CFunc

end FormalDerivativeRiemann
