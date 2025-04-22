import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# 六指数定理：Rolle 零点传播

第四个逻辑块：若连续函数 \(f\) 在 \(N+1\) 个严格递增实节点取零，则其导数在
每对相邻节点之间各有一个零点。相邻区间互不相交，因此这些导数零点互异。

这是零点计数归纳的实分析入口；尚未接入指数和。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 连续函数在 \(N+1\) 个严格递增节点取零，则导数在相邻区间内各有零点。 -/
theorem exists_deriv_zero_between {f : ℝ → ℝ} (hf : Continuous f)
    {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hzero : ∀ i, f (t i) = 0) :
    ∃ c : Fin N → ℝ,
      (∀ i, t i.castSucc < c i ∧ c i < t i.succ) ∧
        (∀ i, deriv f (c i) = 0) := by
  choose c hc using fun i : Fin N =>
    exists_deriv_eq_zero (f := f) (a := t i.castSucc) (b := t i.succ)
      (ht i.castSucc_lt_succ) hf.continuousOn (by rw [hzero, hzero])
  exact ⟨c, fun i => (hc i).1, fun i => (hc i).2⟩

/-- 上述相邻区间内的导数零点严格递增，因而互异。 -/
theorem strictMono_of_mem_Ioo {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {c : Fin N → ℝ} (hc : ∀ i, t i.castSucc < c i ∧ c i < t i.succ) :
    StrictMono c := by
  intro i j hij
  have hle : i.succ ≤ j.castSucc := by
    rw [Fin.le_def]
    simp
    omega
  exact lt_trans (lt_of_lt_of_le (hc i).2 (ht.monotone hle)) (hc j).1

end SixExponentials
end FormalDerivativeSchanuel
