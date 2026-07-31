import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# 单循环在零和空间上的固定向量

设 $\pi$ 是 $\mathrm{Fin}\,d$ 上的一个覆盖全部点的单循环，$x:\mathrm{Fin}\,d\to\mathbb Q$
满足 $\sum_i x_i=0$ 且 $x(\pi i)=x_i$（即在置换作用下不变）。则 $x=0$。

这是 §3(2)「根上读出原子」的线性代数半边：若 Frobenius 在根上的置换是一个完整循环，
则它在零和空间上的不变向量只有零，从而 $\det(1-\sigma\mid V_d)\ne0$（特征零情形）。
-/

namespace FormalDerivativeParity

open Finset

/-- **单循环的零和不变向量为零**。 -/
theorem fixed_zeroSum_eq_zero_of_isCycle {d : ℕ} (π : Equiv.Perm (Fin d))
    (hcycle : π.IsCycle) (hsupp : π.support = Finset.univ)
    (x : Fin d → ℚ) (hsum : ∑ i, x i = 0) (hinv : ∀ i, x (π i) = x i) :
    x = 0 := by
  -- 不变向量在循环上为常数
  have hconst : ∀ i j, x i = x j := by
    intro i j
    have hi' : i ∈ π.support := by rw [hsupp]; exact Finset.mem_univ i
    have hj' : j ∈ π.support := by rw [hsupp]; exact Finset.mem_univ j
    have hi : π i ≠ i := by simpa [Equiv.Perm.mem_support] using hi'
    have hj : π j ≠ j := by simpa [Equiv.Perm.mem_support] using hj'
    have hsc : π.SameCycle i j := hcycle.sameCycle hi hj
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hpow : ∀ n : ℕ, x ((π ^ n) i) = x i := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]
    have hji : x j = x i := by
      rw [← hn]
      exact hpow n
    exact hji.symm
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    funext i
    exact i.elim0
  · let i0 : Fin d := ⟨0, hdpos⟩
    have hxconst : ∀ i, x i = x i0 := fun i => hconst i i0
    have hsum' : (∑ i : Fin d, x i0) = 0 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ => (hxconst i).symm
    have hsum'' : (d : ℚ) * x i0 = 0 := by
      simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum'
    have hdne : (d : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hdpos)
    have hc : x i0 = 0 := by
      rcases mul_eq_zero.mp hsum'' with h | h
      · exact absurd h hdne
      · exact h
    funext i
    simp [hxconst i, hc]

/-- **非传递置换给出非零不变零和向量**：若 $\pi$ 有两个不同的循环类，则零和空间上存在
非零的 $\pi$-不变向量。构造：取两个不同类的加权指示向量
$|C_j|\cdot\mathbf 1_{C_i}-|C_i|\cdot\mathbf 1_{C_j}$。 -/
theorem exists_fixed_zeroSum_of_not_transitive {d : ℕ} (π : Equiv.Perm (Fin d))
    (h : ∃ i j : Fin d, ¬ π.SameCycle i j) :
    ∃ x : Fin d → ℚ, (∑ i, x i = 0) ∧ (∀ i, x (π i) = x i) ∧ x ≠ 0 := by
  classical
  obtain ⟨i, j, hij⟩ := h
  have hji : ¬ π.SameCycle j i := fun h' => hij h'.symm
  let C : Fin d → Finset (Fin d) := fun a => Finset.univ.filter fun k => π.SameCycle a k
  have hmem : ∀ a k, k ∈ C a ↔ π.SameCycle a k := by
    intro a k
    simp [C]
  have hdisj : Disjoint (C i) (C j) := by
    rw [Finset.disjoint_left]
    intro k hki hkj
    exact hij ((hmem i k).mp hki |>.trans ((hmem j k).mp hkj).symm)
  let x : Fin d → ℚ := fun k =>
    if π.SameCycle i k then ((C j).card : ℚ)
    else if π.SameCycle j k then -((C i).card : ℚ) else 0
  have hx_apply : ∀ k, x (π k) = x k := by
    intro k
    have hi : π.SameCycle i (π k) ↔ π.SameCycle i k := Equiv.Perm.sameCycle_apply_right
    have hj : π.SameCycle j (π k) ↔ π.SameCycle j k := Equiv.Perm.sameCycle_apply_right
    simp only [x, hi, hj]
  have hx_sum : (∑ k, x k) = 0 := by
    have hsplit : ∀ k, x k = (if k ∈ C i then ((C j).card : ℚ) else 0) +
        (if k ∈ C j then -((C i).card : ℚ) else 0) := by
      intro k
      by_cases hki : k ∈ C i
      · have hknot : k ∉ C j := Finset.disjoint_left.mp hdisj hki
        have hs_i : π.SameCycle i k := (hmem i k).mp hki
        have hn_j : ¬ π.SameCycle j k := (hmem j k).not.mp hknot
        simp [x, hs_i, hki, hknot]
      · by_cases hkj : k ∈ C j
        · have hs_j : π.SameCycle j k := (hmem j k).mp hkj
          have hn_i : ¬ π.SameCycle i k := (hmem i k).not.mp hki
          simp [x, hs_j, hn_i, hki, hkj]
        · have hn_i : ¬ π.SameCycle i k := (hmem i k).not.mp hki
          have hn_j : ¬ π.SameCycle j k := (hmem j k).not.mp hkj
          simp [x, hn_i, hn_j, hki, hkj]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨x, hx_sum, hx_apply, ?_⟩
  intro hx0
  have hxi : x i = ((C j).card : ℚ) := by
    have hii : π.SameCycle i i := (Equiv.Perm.SameCycle.equivalence π).refl i
    simp [x, hii]
  have hcard : (0 : ℚ) < ((C j).card : ℚ) := by
    have hpos : 0 < (C j).card :=
      Finset.card_pos.mpr ⟨j, (hmem j j).mpr ((Equiv.Perm.SameCycle.equivalence π).refl j)⟩
    exact_mod_cast hpos
  rw [hx0] at hxi
  exact (ne_of_gt hcard) hxi.symm

end FormalDerivativeParity
