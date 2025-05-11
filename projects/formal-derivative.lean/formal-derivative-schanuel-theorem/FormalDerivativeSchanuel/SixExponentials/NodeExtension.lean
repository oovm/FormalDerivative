import Mathlib.Basic.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-!
# 六指数定理：有限递增节点的全局延拓

第二十个逻辑块：把有限严格递增节点序列 `a : Fin N → ℝ` 延拓为
全局严格递增序列 `u : ℕ → ℝ`，且保持前 `N` 项不变。

延拓定义为

`u n = a_{min n (N-1)} + (n - min n (N-1))`。

这是把 Newton 差商理论（要求全局严格递增序列）应用到有限节点集上的接口。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 有限严格递增节点的全局延拓。 -/
noncomputable def extendNodes {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) : ℕ → ℝ :=
  fun n =>
    a ⟨min n (N - 1), Nat.lt_of_le_of_lt (Nat.min_le_right n (N - 1))
      (Nat.sub_lt hN Nat.zero_lt_one)⟩ + ((n - min n (N - 1) : ℕ) : ℝ)

/-- 延拓在 `n < N` 处等于原节点。 -/
theorem extendNodes_of_lt {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) {n : ℕ} (hn : n < N) :
    extendNodes hN a n = a ⟨n, hn⟩ := by
  have hmin : min n (N - 1) = n := Nat.min_eq_left (by omega)
  simp [extendNodes, hmin]

/-- 延拓在 `n ≥ N` 处的显式值。 -/
theorem extendNodes_of_ge {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) {n : ℕ} (hn : N ≤ n) :
    extendNodes hN a n =
      a ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ + ((n - (N - 1) : ℕ) : ℝ) := by
  have hmin : min n (N - 1) = N - 1 := Nat.min_eq_right (by omega)
  simp [extendNodes, hmin]

/-- 延拓在前 `N` 项上与原节点一致。 -/
theorem extendNodes_apply_fin {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) (n : Fin N) :
    extendNodes hN a n = a n := by
  simpa using extendNodes_of_lt hN a n.isLt

/-- 延拓保持严格递增。 -/
theorem extendNodes_strictMono {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha : StrictMono a) : StrictMono (extendNodes hN a) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  by_cases h : n + 1 < N
  · rw [extendNodes_of_lt hN a (by omega), extendNodes_of_lt hN a h]
    exact ha (by simp)
  · have hNn : N ≤ n + 1 := Nat.le_of_not_lt h
    by_cases hi : n < N
    · rw [extendNodes_of_lt hN a hi, extendNodes_of_ge hN a hNn]
      have hile : a ⟨n, hi⟩ ≤ a ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
        apply ha.monotone
        exact Fin.le_def.mpr (by simp only [Fin.val_mk]; omega)
      have hdiff : (0 : ℝ) < ((n + 1 - (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n + 1 - (N - 1))
      linarith
    · have hn : N ≤ n := Nat.le_of_not_lt hi
      rw [extendNodes_of_ge hN a hn, extendNodes_of_ge hN a hNn]
      have hdiff : ((n - (N - 1) : ℕ) : ℝ) < ((n + 1 - (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - (N - 1) < n + 1 - (N - 1))
      linarith

end SixExponentials
end FormalDerivativeSchanuel
