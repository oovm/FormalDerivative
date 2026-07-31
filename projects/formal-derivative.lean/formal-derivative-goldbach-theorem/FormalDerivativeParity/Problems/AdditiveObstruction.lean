import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# 加性障碍（§7.2）

有限域上，加性多项式 `L = X · M`（`M` 不可约、次数 `> 1`）在底域上是双射，
故对每个常数 `c`，`L + c` 恒有一次因子。帮第一端 `L/X` 成为原子的同一结构，
强制第二端 `L + c` 分裂。纯结构证明，不依赖 `decide`，绕开 `ZMod 3` 可计算性障碍。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 不可约且次数 `> 1` 的多项式在底域无根。 -/
theorem no_root_of_irreducible {F : Type*} [Field F] {M : F[X]}
    (hM : Irreducible M) (hdM : 1 < M.natDegree) : ∀ x : F, M.eval x ≠ 0 := by
  intro x hx
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot (R := F) (p := M) (a := x)).mpr hx
  have hxu : ¬ IsUnit (X - C x) := by
    intro hu
    rw [isUnit_iff_degree_eq_zero, degree_X_sub_C] at hu
    exact absurd hu (by simp)
  have hqu : IsUnit q := (hM.isUnit_or_isUnit hq).resolve_left hxu
  have hdeg := (isUnit_iff_degree_eq_zero (R := F)).mp hqu
  have hnq : q.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg)
  have h1 : M.natDegree = 1 := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero x) (IsUnit.ne_zero hqu),
      natDegree_X_sub_C, hnq]
  linarith

/-- **加性障碍**：有限域 `F` 上 `L = X · M` 加性、`M` 不可约且次数 `> 1`，
则对每个 `c`，`L + C c` 有首一一次因子。 -/
theorem additive_obstruction {F : Type*} [Field F] [Fintype F] (L M : F[X])
    (hadd : ∀ x y : F, L.eval (x + y) = L.eval x + L.eval y)
    (hX : L = X * M) (hM : Irreducible M) (hdM : 1 < M.natDegree) (c : F) :
    ∃ u : F, (X - C u) ∣ (L + C c) := by
  have hMroot := no_root_of_irreducible hM hdM
  have hL0 : L.eval 0 = 0 := by
    have h := hadd 0 0
    simp at h
    exact h
  have hker : ∀ z : F, L.eval z = 0 → z = 0 := by
    intro z hz
    by_contra hnz
    rw [hX, eval_mul] at hz
    cases mul_eq_zero.mp hz with
    | inl h0 => rw [eval_X] at h0; exact hnz h0
    | inr hm => exact hMroot z hm
  have hneg : ∀ y : F, L.eval (-y) = -(L.eval y) := by
    intro y
    have t := hadd y (-y)
    have : y + -y = 0 := by abel
    rw [this, hL0] at t
    exact (neg_eq_iff_add_eq_zero.mpr t.symm).symm
  have hinj : Function.Injective (fun x : F => L.eval x) := by
    intro x y hxy
    simp only [] at hxy
    have h1 : L.eval (x - y) = 0 := by
      rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x - y) h1)
  have hsurj : Function.Surjective (fun x : F => L.eval x) :=
    Finite.surjective_of_injective hinj
  obtain ⟨u, hu⟩ := hsurj (-c)
  simp only [] at hu
  refine ⟨u, (dvd_iff_isRoot (R := F) (p := L + C c) (a := u)).mpr ?_⟩
  rw [Polynomial.IsRoot, eval_add, eval_C, hu]
  abel

end FormalDerivativeParity
