import FormalDerivativeSzpiro.MarkedMinorSelect

/-! Triangular witnesses certify independence modulo a subspace.
They will not enter any estimate of the determinant. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Finset
open scoped Classical

variable {K R B W : Type*} [Field K] [Fintype R] [Fintype B]

theorem minor_separate {D : R → W → K} (hi : LinearIndependent K D)
    (P : B → W → K) (rank : B → ℕ) (read : B → (W → K) →ₗ[K] K)
    (hD : ∀ b r, read b (D r) = 0)
    (hone : ∀ b, read b (P b) = 1)
    (hzero : ∀ b c, b ≠ c → rank c ≤ rank b → read b (P c) = 0) :
    LinearIndependent K (Sum.elim D P) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  simp only [Sum.elim_inl,Sum.elim_inr] at ha
  have hb (b : B) : a (.inr b) = 0 := by
    by_contra hn
    let s := univ.filter (fun c => a (.inr c) ≠ 0)
    have hmem : b ∈ s := mem_filter.mpr ⟨mem_univ _,hn⟩
    obtain ⟨j,hj,hmax⟩ := exists_max_image s rank ⟨b,hmem⟩
    have he := congrArg (read j) ha
    rw [map_add,map_sum,map_sum,map_zero] at he
    simp only [map_smul,hD,smul_zero,sum_const_zero,zero_add] at he
    rw [sum_eq_single_of_mem j (mem_univ j)] at he
    · rw [hone,smul_eq_mul,mul_one] at he
      exact (mem_filter.mp hj).2 he
    · intro k _ hkj
      by_cases hk : a (.inr k) = 0
      · rw [hk,zero_smul]
      rw [hzero j k hkj.symm (hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)),smul_zero]
  cases i with
  | inr b => exact hb b
  | inl r =>
    simp only [hb,zero_smul,sum_const_zero,add_zero] at ha
    exact Fintype.linearIndependent_iff.mp hi (fun i => a (.inl i)) ha r

end FormalDerivative.Szpiro.FieldProfile.Line
