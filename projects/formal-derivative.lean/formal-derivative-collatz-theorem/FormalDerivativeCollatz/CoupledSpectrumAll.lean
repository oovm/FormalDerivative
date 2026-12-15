import FormalDerivativeCollatz.CoupledSpectrumDiscount

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Sum over actual distinct integers, retaining every multiplicity.
The upper bound is uniform over the set of first entry points. -/
theorem rank_sum {A : Finset ℕ} {S : Set ℕ} (hs : ForwardSpine S)
    {a z : ℕ → ℕ} (he : ∀ i ∈ A, FirstEntry S i (a i) (z i)) (hp : ∀ i ∈ A, 0 < i)
    {h : ℕ → ℝ} (hn : ∀ i, 0 ≤ h i) (hm : Antitone h)
    (ht : Summable (fun r : ℕ => h (2^r))) :
    ∑ i ∈ A, rankTerm S a z h i ≤ (∑' r : ℕ, (32:ℝ)^32 * h (2^r)) +
      h 1 * (9929*31^32 / (1 - (2*31^32)/32^32)) := by
  classical
  let B := A.filter fun i => LowRank S i (a i) (z i)
  have hc : B ⊆ A := filter_subset _ _
  rw [← sum_sdiff hc]
  apply add_le_add
  · exact high_rank_sum (fun i hi => hp i (mem_sdiff.mp hi).1)
      (fun i hi hl => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hl⟩)) hn hm ht
  have hb := low_rank_reciprocal (A := B) hs (a := a) (z := z)
    (fun i hi => he i (hc hi)) (fun i hi => hp i (hc hi)) (fun _ hi => (mem_filter.mp hi).2)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (hn 1))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [rankTerm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hm (Nat.succ_pos _)) (by positivity)

theorem all_rank_summable {S : Set ℕ} (hs : ForwardSpine S)
    {a z : ℕ → ℕ} (he : ∀ i, 0 < i → FirstEntry S i (a i) (z i))
    {h : ℕ → ℝ} (hn : ∀ i, 0 ≤ h i) (hm : Antitone h)
    (ht : Summable (fun r : ℕ => h (2^r))) : Summable (rankTerm S a z h) := by
  refine summable_of_sum_le (c := (∑' r : ℕ, (32:ℝ)^32 * h (2^r)) +
    h 1 * (9929*31^32 / (1 - (2*31^32)/32^32)))
    (fun i => div_nonneg (hn _) (Nat.cast_nonneg i)) ?_
  intro A
  have hh : ∑ i ∈ A, rankTerm S a z h i = ∑ i ∈ A.erase 0, rankTerm S a z h i := by
    symm
    apply sum_subset (erase_subset _ _)
    intro i hi hi'
    have : i = 0 := by by_contra hu; exact hi' (mem_erase.mpr ⟨hu, hi⟩)
    simp [this, rankTerm]
  rw [hh]
  exact rank_sum hs (fun i hi => he i (Nat.pos_of_ne_zero (mem_erase.mp hi).1))
    (fun _ hi => Nat.pos_of_ne_zero (mem_erase.mp hi).1) hn hm ht

end FormalDerivativeCollatz.Coupling
