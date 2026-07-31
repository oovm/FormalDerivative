import Mathlib.GroupTheory.Perm.Cycle.Factors
import FormalDerivativeParity.Problems.PermZeroSumFixed

/-!
# 零和空间固定空间判据（完整形式）

$d\ge2$ 时，置换 $\pi$ 在零和空间 $V_d=\{x:\sum x_i=0\}$ 上无非零不变向量
$$\iff$$
$\pi$ 传递（任意两点在同一循环），即 $\pi$ 是一个覆盖全部点的单循环。

两个方向分别由 `fixed_zeroSum_eq_zero_of_isCycle` 与
`exists_fixed_zeroSum_of_not_transitive` 提供；本模块补上传递 $\Rightarrow$ 单循环的
组合引理并合成等价。
-/

namespace FormalDerivativeParity

open Finset

/-- 传递置换（所有点在同一循环）在 $d\ge2$ 时是覆盖全部点的单循环。 -/
theorem isCycle_support_of_forall_sameCycle {d : ℕ} (hd : 2 ≤ d) (π : Equiv.Perm (Fin d))
    (htrans : ∀ i j : Fin d, π.SameCycle i j) :
    π.IsCycle ∧ π.support = Finset.univ := by
  -- 存在非不动点
  have hne : ∃ i : Fin d, π i ≠ i := by
    by_contra h
    push Not at h
    have h0 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
      intro hh
      have hv := congrArg Fin.val hh
      simp at hv
    have hsc : π.SameCycle (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩ := htrans _ _
    have hpow_all : ∀ n : ℕ, (π ^ n) (⟨0, by omega⟩ : Fin d) = ⟨0, by omega⟩ := by
      intro n
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h _]
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have heq : (⟨1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := by
      rw [← hn]
      exact hpow_all n
    exact h0 heq.symm
  obtain ⟨i0, hi0⟩ := hne
  -- 单循环
  have hcycle : π.IsCycle := ⟨i0, hi0, fun y hy => htrans i0 y⟩
  -- 支撑为全集
  have hsupp : π.support = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    rw [Equiv.Perm.mem_support]
    by_contra hfix
    have hfixi : π i = i := hfix
    have hex : ∃ j : Fin d, j ≠ i := by
      by_cases hi : i = (⟨0, by omega⟩ : Fin d)
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [hi]
        intro hh
        have hv := congrArg Fin.val hh
        simp at hv
      · exact ⟨⟨0, by omega⟩, fun hh => hi hh.symm⟩
    obtain ⟨j, hj⟩ := hex
    have hpow_all : ∀ n : ℕ, (π ^ n) i = i := by
      intro n
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfixi]
    obtain ⟨n, hn⟩ := (htrans i j).exists_nat_pow_eq
    have hji : j = i := by
      rw [← hn]
      exact hpow_all n
    exact hj hji
  exact ⟨hcycle, hsupp⟩

/-- **零和空间固定空间判据**。 -/
theorem fixedSpace_trivial_iff_transitive {d : ℕ} (hd : 2 ≤ d) (π : Equiv.Perm (Fin d)) :
    (∀ x : Fin d → ℚ, (∑ i, x i = 0) → (∀ i, x (π i) = x i) → x = 0) ↔
      (∀ i j : Fin d, π.SameCycle i j) := by
  constructor
  · intro htriv i j
    by_contra hconv
    obtain ⟨x, hsum, hinv, hne⟩ :=
      exists_fixed_zeroSum_of_not_transitive π ⟨i, j, hconv⟩
    exact hne (htriv x hsum hinv)
  · intro htrans
    obtain ⟨hcycle, hsupp⟩ := isCycle_support_of_forall_sameCycle hd π htrans
    exact fixed_zeroSum_eq_zero_of_isCycle π hcycle hsupp

end FormalDerivativeParity
