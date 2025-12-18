import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# 双索引求和按 `i + j` 分层的重排（解析求值的基础件）

对可和的双重族 `f : ℕ × ℕ → α`（`α` 为完备非阿基米德加法群），
按对角线 `i + j = n` 分组：

`Σ_p f p = Σ_n Σ_{j ≤ n} f (n − j, j)`。

实现：把 `ℕ × ℕ` 与 `Σ n, Fin (n+1)` 的显式等价 `(i,j) ↦ ⟨i+j, j⟩` 代入
`Equiv.tsum_eq` 与 `Summable.tsum_sigma`，再用 `Fin.sum_univ_eq_sum_range`
把有限 `tsum` 化为 `Finset.range` 上的和。
-/

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

/-- 双索引与分层 sigma 型的显式等价：`(i,j) ↦ ⟨i+j, j⟩`。 -/
def natProdEquivSigmaFin : (Σ n : ℕ, Fin (n + 1)) ≃ (ℕ × ℕ) where
  toFun q := (q.1 - q.2.val, q.2.val)
  invFun p := ⟨p.1 + p.2, ⟨p.2, Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩⟩
  left_inv q := by
    obtain ⟨n, ⟨j, hj⟩⟩ := q
    have hji : j ≤ n := Nat.le_of_lt_succ hj
    have h : n - j + j = n := Nat.sub_add_cancel hji
    refine Sigma.ext h ?_
    exact (Fin.heq_ext_iff (congrArg (fun m => m + 1) h)).mpr rfl
  right_inv p := by
    obtain ⟨i, j⟩ := p
    show (i + j - j, j) = (i, j)
    have h : i + j - j = i := by omega
    rw [h]

/-- **对角分层重排**：`Σ_p f p = Σ_n Σ_{j ≤ n} f (n − j, j)`。 -/
theorem tsum_prod_eq_tsum_fibers {α : Type*} [AddCommGroup α] [UniformSpace α]
    [IsUniformAddGroup α] [CompleteSpace α] [T0Space α]
    (f : ℕ × ℕ → α) (hf : Summable f) :
    ∑' p : ℕ × ℕ, f p
      = ∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), f (n - j, j) := by
  rw [← Equiv.tsum_eq natProdEquivSigmaFin f]
  have hfe : Summable fun c : (Σ n : ℕ, Fin (n + 1)) => f (natProdEquivSigmaFin c) :=
    (Equiv.summable_iff (f := f) natProdEquivSigmaFin).mpr hf
  rw [Summable.tsum_sigma hfe]
  congr 1
  funext n
  rw [tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun j => f (n - j, j)) (n + 1)

end OmegaGen
end Positive
end FormalDerivativeSchanuel
