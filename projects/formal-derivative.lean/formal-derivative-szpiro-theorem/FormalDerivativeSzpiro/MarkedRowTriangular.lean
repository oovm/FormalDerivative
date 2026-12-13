import FormalDerivativeSzpiro.MarkedRowDirectionPrice
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The diagonal may have several channels with the same priority.
Only one side of the off-diagonal is required to vanish. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Finset
open scoped Classical

theorem row_triangular_bound {K U V : Type*} [Field K] [Fintype U] [Fintype V]
    (rank : U → ℕ) (P : U → V → K) (read : U → (V → K) →ₗ[K] K)
    (hone : ∀ i, read i (P i) = 1)
    (hzero : ∀ i j, i ≠ j → rank j ≤ rank i → read i (P j) = 0) :
    Fintype.card U ≤ Fintype.card V := by
  have hlin : LinearIndependent K P := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    by_contra hn
    let s := univ.filter (fun j => a j ≠ 0)
    have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,hn⟩
    obtain ⟨j,hj,hmax⟩ := exists_max_image s rank ⟨i,hi⟩
    have he := congrArg (read j) ha
    rw [map_sum,map_zero,sum_eq_single_of_mem j (mem_univ j)] at he
    · rw [map_smul,hone,smul_eq_mul,mul_one] at he
      exact (mem_filter.mp hj).2 he
    · intro k _ hkj
      rw [map_smul]
      by_cases hk : a k = 0
      · rw [hk,zero_smul]
      rw [hzero j k hkj.symm (hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)),smul_zero]
  simpa only [Module.finrank_pi] using hlin.fintype_card_le_finrank

end FormalDerivative.Szpiro.FieldProfile.Line
