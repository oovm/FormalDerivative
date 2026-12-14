import FormalDerivativeCollatz.PrimitiveCycle

/-! 总差额一次求和。允许无限多个不同的周期，但不允许把同一周期的
不同起点作为新周期计入。正差额可和仍允许无穷多个趋于零的差额。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {ι : Type*} {c : ι → PrimitiveCycle}

theorem cycle_family_gap_bound (s : Finset ι)
    (hd : Set.PairwiseDisjoint (s : Set ι) (fun i => (c i).support)) (p : ℕ)
    (hl : ∀ i ∈ s, ∀ n ∈ (c i).support, 32 ^ p ≤ n) :
    ∑ i ∈ s, (c i).gap ≤ 992 * (31/32 : ℝ) ^ p := by
  have hm := periodic_mass_bound (s := s.biUnion (fun i => (c i).support)) (by
    intro n hn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
    exact (c i).returns hi) p (by
      intro n hn
      obtain ⟨i,hsi,hi⟩ := mem_biUnion.mp hn
      exact hl i hsi n hi)
  rw [sum_biUnion hd] at hm
  refine (sum_le_sum (fun i _ => (c i).gap_le_mass)).trans ?_
  rw [← sum_div]
  linarith

theorem cycle_family_gap_summable
    (hd : Pairwise (fun i j => Disjoint (c i).support (c j).support)) :
    Summable (fun i => (c i).gap) := by
  refine summable_of_sum_le (c := 992) (fun i => (c i).gap_pos.le) (fun s => ?_)
  have hb := cycle_family_gap_bound (c := c) s (fun i _ j _ hij => hd hij) 0 (by
    intro i _ n hn
    obtain ⟨k,_,rfl⟩ := mem_image.mp hn
    rw [pow_zero]
    have := Nat.odd_iff.mp ((c i).odd k)
    omega)
  simpa only [pow_zero,mul_one] using hb

end FormalDerivativeCollatz
