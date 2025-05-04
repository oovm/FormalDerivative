import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# 六指数定理：迭代 Rolle 定理

第十二个逻辑块：若 $f$ 在 $\mathbb R$ 上有 $k$ 阶连续导数，且 $f$ 在
$z_0<z_1<\cdots<z_k$ 处取零，则 $k$ 阶导数 $f^{(k)}$ 在
$[z_0,z_k]$ 内某点取零。

这是 Newton 差商中值定理的分析核心：插值误差在 $k+1$ 个节点取零，
逐次使用 Rolle 定理即可把零点数消耗到 $k$ 阶导数上。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 迭代 Rolle 定理。 -/
theorem exists_iteratedDeriv_eq_zero_of_roots :
    ∀ (k : ℕ) {f : ℝ → ℝ} (z : Fin (k + 1) → ℝ),
      ContDiff ℝ k f → StrictMono z → (∀ i, f (z i) = 0) →
      ∃ ξ ∈ Set.Icc (z 0) (z (Fin.last k)), iteratedDeriv k f ξ = 0
  | 0, f, z, _, _, hroot =>
      ⟨z 0, by simp, by simpa using hroot 0⟩
  | k + 1, f, z, hf, hz, hroot => by
      have hstep : ∀ i : Fin (k + 1),
          ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv f c = 0 := by
        intro i
        exact exists_deriv_eq_zero (hz i.castSucc_lt_succ)
          hf.continuous.continuousOn (by simp [hroot])
      choose w hw_mem hw_zero using hstep
      have hw_mono : StrictMono w := by
        intro i j hij
        have h1 : w i < z i.succ := (hw_mem i).2
        have h2 : z j.castSucc < w j := (hw_mem j).1
        have h3 : z i.succ ≤ z j.castSucc :=
          hz.monotone (Fin.succ_le_castSucc_iff.mpr hij)
        linarith
      obtain ⟨ξ, hξ_mem, hξ⟩ :=
        exists_iteratedDeriv_eq_zero_of_roots k (f := deriv f) w hf.deriv' hw_mono hw_zero
      refine ⟨ξ, ?_, ?_⟩
      · rw [Set.mem_Icc] at hξ_mem ⊢
        constructor
        · have h0 : z 0 ≤ w 0 := by
            have h := (hw_mem 0).1.le
            simpa using h
          exact h0.trans hξ_mem.1
        · have hlast : w (Fin.last k) ≤ z (Fin.last (k + 1)) := by
            have h := (hw_mem (Fin.last k)).2.le
            simpa using h
          exact hξ_mem.2.trans hlast
      · rw [iteratedDeriv_succ']
        exact hξ

end SixExponentials
end FormalDerivativeSchanuel
