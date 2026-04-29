import Mathlib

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

end FormalDerivativeParity
