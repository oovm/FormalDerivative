import FormalDerivativeCollatz.SlopeCrowding

/-! Widely separated returns do not suffice: a large cluster of low
slopes forces a further observation outside all geometric envelopes. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 950000

private theorem distance_sum {q : ℝ} (hq : 0 < q) (hu : q < 1) (m L t : ℕ) :
    ∑ j ∈ range L, q ^ ((m+j-t)+(t-(m+j))) ≤ 2 * (1-q)⁻¹ := by
  let f := fun j : ℕ => ((m+j-t)+(t-(m+j)))
  have bound (s : Finset ℕ) (hi : Set.InjOn f (s : Set ℕ)) :
      ∑ j ∈ s, q ^ f j ≤ (1-q)⁻¹ := by
    have hh := hasSum_geometric_of_lt_one hq.le hu
    rw [← hh.tsum_eq]
    have he : ∑ j ∈ s, q ^ f j = ∑ i ∈ s.image f, q ^ i := (sum_image hi).symm
    rw [he]
    exact hh.summable.sum_le_tsum _ (fun i _ => by positivity)
  let s := (range L).filter fun j => m+j ≤ t
  have hs : s ⊆ range L := filter_subset _ _
  have h₁ := bound s (by
    intro i hi j hj he
    have h := (mem_filter.mp hi).2
    have g := (mem_filter.mp hj).2
    unfold f at he
    omega)
  have h₂ := bound (range L \ s) (by
    intro i hi j hj he
    have hv (u : ℕ) (hu : u ∈ range L \ s) : t < m+u := by
      obtain ⟨hl,hn⟩ := mem_sdiff.mp hu
      exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hl,h⟩)
    have := hv i hi
    have := hv j hj
    unfold f at he
    omega)
  rw [← sum_sdiff hs,two_mul]
  exact add_le_add h₂ h₁

theorem commonStart_extra_visit {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i, 0 < a i)
    (hc : CommonStart a n) (hs : Summable (fun i => (prefixSlope a i)⁻¹))
    {A q : ℝ} (hp : 0 < A) (hq : 0 < q) (hu : q < 1) :
    ∃ N : ℕ, ∀ (s : Finset ℕ) (m L : ℕ) (B W : ℝ), N ≤ s.card → 0 ≤ B →
      0 ≤ W → W ≤ A*s.card → (∀ i ∈ s, m ≤ i ∧ i ≤ m+L) →
      (∀ i ∈ s, B ≤ prefixSlope a i ∧ prefixSlope a i ≤ B+W) →
      ∃ j < L, ∀ t ∈ s, A * q ^ ((m+j-t)+(t-(m+j))) < B / prefixSlope a (m+j) := by
  have hpos : 0 < 1-q := by linarith
  obtain ⟨N,hN⟩ := commonStart_band_cost ha hc hs
    (show 0 < A + A * (2*(1-q)⁻¹) / 3 by positivity)
  refine ⟨N,fun s m L B W hn hb hw hc' ht hd => ?_⟩
  have hh := hN s m L B W hn hb hw ht hd
  by_contra! hf
  have he : B * (∑ j ∈ range L, (prefixSlope a (m+j))⁻¹) ≤
      s.card * (A * (2*(1-q)⁻¹)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ range L, ∑ t ∈ s, A * q ^ ((m+j-t)+(t-(m+j))) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨t,ht',htq⟩ := hf j (mem_range.mp hj)
        rw [← div_eq_mul_inv]
        exact htq.trans (single_le_sum (f := fun t => A * q ^ ((m+j-t)+(t-(m+j))))
          (fun _ _ => by positivity) ht')
      _ ≤ ∑ _t ∈ s, A * (2*(1-q)⁻¹) := by
        rw [sum_comm]
        apply sum_le_sum
        intro t _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (distance_sum hq hu m L t) hp.le
      _ = _ := by simp
  unfold bandCost at hh
  linarith only [hh,he,hc']

end FormalDerivativeCollatz
