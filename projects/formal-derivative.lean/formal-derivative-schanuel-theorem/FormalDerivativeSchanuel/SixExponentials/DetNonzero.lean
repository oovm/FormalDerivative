import FormalDerivativeSchanuel.SixExponentials.ZeroCount
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Finset.Sort

/-!
# 六指数定理：指数矩阵非奇异

第六个逻辑块：由零点计数归纳推出

\[
\det\bigl(e^{\mu_it_j}\bigr)\ne0
\]

其中 \(\mu_i\) 互异，节点 \(t_j\) 严格递增。

证明：若行列式为零，取核向量 \(c\ne0\)。把 \(c\) 限制到其支撑集 \(s\)，
则 \(s\) 上的指数和在全部节点取零；用 `expSum_zero_count_aux` 得到矛盾。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

open Matrix

/-- 指数矩阵非奇异。 -/
theorem det_exp_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (μ t : ι → ℝ) (hμ : Function.Injective μ) (ht : StrictMono t) :
    (Matrix.of (fun i j : ι => Real.exp (μ i * t j))).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hcne, hc0⟩ :=
    (Matrix.exists_vecMul_eq_zero_iff).mpr hdet
  let s : Finset ι := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hcne
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have hμs : ∀ i ∈ s, ∀ j ∈ s, μ i = μ j → i = j :=
    fun i _ j _ h => hμ h
  have hcs : ∀ i ∈ s, c i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hts : StrictMono (fun k : Fin s.card => t (e k)) := by
    intro k l hkl
    exact ht (e.strictMono hkl)
  have hzero : ∀ k : Fin s.card, expSumOn s μ c (t (e k)) = 0 := by
    intro k
    have hcol := congrFun hc0 (e k)
    have hsum : (∑ i ∈ s, c i * Real.exp (μ i * t (e k))) =
        ∑ i, c i * Real.exp (μ i * t (e k)) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hi
      have hci : c i = 0 := by
        by_contra h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [hci]
    have hfull : (∑ i, c i * Real.exp (μ i * t (e k))) = 0 := by
      simpa [Matrix.vecMul, dotProduct, Matrix.of_apply] using hcol
    dsimp [expSumOn]
    rw [hsum, hfull]
  exact expSum_zero_count_aux s μ c hs hμs hcs ⟨_, hts, hzero⟩

end SixExponentials
end FormalDerivativeSchanuel
