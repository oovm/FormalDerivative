import FormalDerivativeCollatz.CoupledSpectrumRank

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- This counts individual integers, including all repetitions of the
same entry derivative, up to a prescribed rank within each triple. -/
theorem low_rank_card {A : Finset ℕ} {S : Set ℕ} (hs : ForwardSpine S)
    {a z : ℕ → ℕ} (he : ∀ i ∈ A, FirstEntry S i (a i) (z i)) (hp : ∀ i ∈ A, 0 < i)
    (r k : ℕ) (hu : ∀ i ∈ A, i < 32^r)
    (hk : ∀ i ∈ A, (earlierSources S i (a i) (z i)).card < k) :
    A.card ≤ k * (9929*31^r) := by
  classical
  let d := fun i => (earlierSources S i (a i) (z i)).card
  have hm : ∀ i ∈ A, d i ∈ range k := fun i hi => mem_range.mpr (hk i hi)
  calc
    _ = ∑ i ∈ A, (1:ℕ) := by simp
    _ = ∑ j ∈ range k, ∑ _i ∈ A with d _i = j, (1:ℕ) :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ _j ∈ range k, (9929*31^r) := by
      apply sum_le_sum
      intro j _
      let C := A.filter fun i => d i = j
      have hc : C ⊆ A := filter_subset _ _
      have he' := fun i (hi : i ∈ C) => he i (hc hi)
      have hd := fixed_rank_distinct he' (fun i hi => hp i (hc hi))
        (k := j) (fun _ hi => (mem_filter.mp hi).2)
      simpa using spectrum_power hs hd he' r (fun i hi => hu i (hc hi))
    _ = _ := by simp

/-- There is a power gap between the contribution of low ranks and the
height scale. Both exponents are integers to keep the statement exact. -/
theorem low_rank_block {A : Finset ℕ} {S : Set ℕ} (hs : ForwardSpine S)
    {a z : ℕ → ℕ} (he : ∀ i ∈ A, FirstEntry S i (a i) (z i)) (hp : ∀ i ∈ A, 0 < i)
    (r : ℕ) (hu : ∀ i ∈ A, i < (32^32)^(r+1))
    (hk : ∀ i ∈ A, (earlierSources S i (a i) (z i)).card < 2^r) :
    A.card ≤ (9929*31^32) * (2*31^32)^r := by
  have h := low_rank_card hs he hp (32*(r+1)) (2^r)
    (fun i hi => by rw [pow_mul]; exact hu i hi) hk
  rw [pow_mul, pow_succ] at h
  rw [mul_pow]
  exact h.trans_eq (by ring)

end FormalDerivativeCollatz.Coupling
