import FormalDerivativeCollatz.CoupledCutValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 右端贪心基与左端贪心基的时间差，由每个切口两侧的交维数决定。
leftLate 是左基中落在切口严格右侧的个数。 -/
theorem cutRank_step {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B : Submodule K V) (leftLate : ℕ)
    (h : leftLate + Module.finrank K A = Module.finrank K ↥(A ⊔ B)) :
    leftLate + Module.finrank K ↥(A ⊓ B) = Module.finrank K B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

/-- 同一非零差异方向可跨过多个时间单位，每一处只收一次。
左右基的具体选择只通过各自的前缀、后缀秩进入。 -/
theorem cutRank_length {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (A B : ℕ → Submodule K V)
    (leftLate : ℕ → ℕ) (S : Finset ℕ) (hs : S ⊆ range n)
    (hr : ∀ t < n, leftLate t + Module.finrank K (A t) =
      Module.finrank K ↥(A t ⊔ B t))
    (hw : ∀ t ∈ S, ∃ z : V, z ≠ 0 ∧ z ∈ A t ∧ z ∈ B t) :
    (∑ t ∈ range n, leftLate t) + S.card ≤ ∑ t ∈ range n, Module.finrank K (B t) := by
  have hle : S.card ≤ ∑ t ∈ range n, Module.finrank K ↥(A t ⊓ B t) := by
    calc
      S.card = ∑ _t ∈ S, (1:ℕ) := by simp
      _ ≤ ∑ t ∈ S, Module.finrank K ↥(A t ⊓ B t) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨z,hz,ha,hb⟩ := hw t ht
        have hp : 0 < Module.finrank K ↥(A t ⊓ B t) := by
          apply Module.finrank_pos_iff_exists_ne_zero.mpr
          refine ⟨⟨z,ha,hb⟩,?_⟩
          intro he
          exact hz (congrArg Subtype.val he)
        exact hp
      _ ≤ _ := sum_le_sum_of_subset hs
  refine (Nat.add_le_add_left hle _).trans ?_
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun t ht => cutRank_step (A t) (B t) (leftLate t)
    (hr t (mem_range.mp ht)))

/-- 把逐时刻尚未出现的基向量数加起来，等于所有标签时刻之和。 -/
theorem cutRank_time {n r : ℕ} (stamp : Fin r → ℕ) (hb : ∀ i, stamp i ≤ n) :
    (∑ t ∈ range n, ∑ i : Fin r, if t < stamp i then 1 else 0) =
      ∑ i : Fin r, stamp i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hi := hb i
  have he : (range n).filter (fun t => t < stamp i) = range (stamp i) := by
    ext t
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,he]
  simp

end FormalDerivativeCollatz.Coupling
