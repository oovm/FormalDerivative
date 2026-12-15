import FormalDerivativeCollatz.CoupledSpectrumBound

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- One upper bound for a sum over arbitrary heights, by grouping the
sources into geometric shells. -/
theorem shell_sum_bound {ι : Type*} (A : Finset ι) (v : ι → ℕ) {B : ℕ} (hb : 1 < B)
    {f : ι → ℝ} {g : ℕ → ℝ} (hg : Summable g) (hn : ∀ r, 0 ≤ g r)
    (hu : ∀ r, ∀ C : Finset ι, C ⊆ A → (∀ i ∈ C, B^r ≤ v i ∧ v i < B^(r+1)) →
      ∑ i ∈ C, f i ≤ g r) (hv : ∀ i ∈ A, 0 < v i) :
    ∑ i ∈ A, f i ≤ ∑' r, g r := by
  let d := fun i => Nat.log B (v i)
  have hm : ∀ i ∈ A, d i ∈ A.image d := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm f]
  apply le_trans _ (hg.sum_le_tsum (A.image d) (fun r _ => hn r))
  refine sum_le_sum fun r _ => hu r _ (filter_subset _ _) ?_
  intro i hi
  obtain ⟨ha, rfl⟩ := mem_filter.mp hi
  exact ⟨Nat.pow_log_le_self _ (hv i ha).ne', Nat.lt_pow_succ_log_self hb _⟩

/-- Sum over all distinct entry clocks, allowing arbitrary positive
source representatives. The bound is uniform over the chosen spine. -/
theorem spectrum_sum {ι : Type*} {A : Finset ι} {S : Set ℕ} (hs : ForwardSpine S)
    {v a z : ι → ℕ} (hd : DistinctEntries A v a z)
    (he : ∀ i ∈ A, FirstEntry S (v i) (a i) (z i)) (hv : ∀ i ∈ A, 0 < v i)
    {b : ℝ} (hb : 31 < b) {f : ι → ℝ}
    (hf : ∀ i ∈ A, ∀ r : ℕ, 32^r ≤ v i → f i ≤ (b^r)⁻¹) :
    ∑ i ∈ A, f i ≤ 307799 / (1-31/b) := by
  have hp : 0 < b := by linarith
  have hp' : 0 ≤ 31/b := by positivity
  have hlt := (div_lt_one hp).mpr hb
  have hg := (summable_geometric_of_lt_one hp' hlt).mul_left 307799
  have hB : (∑' r : ℕ, 307799 * (31/b)^r) = 307799 / (1-31/b) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hp' hlt, div_eq_mul_inv 307799]
  rw [← hB]
  refine shell_sum_bound A v (by decide : 1 < 32) hg (fun _ => by positivity) ?_ hv
  intro r C hc hu
  have hh := spectrum_power hs (v := v) (a := a) (z := z) (A := C)
    (fun _ hi _ hj h => hd (hc hi) (hc hj) h) (fun i hi => he i (hc hi)) (r+1)
    (fun i hi => (hu i hi).2)
  calc
    _ ≤ ∑ _i ∈ C, (b^r)⁻¹ := sum_le_sum fun i hi => hf i (hc hi) r (hu i hi).1
    _ = C.card * (b^r)⁻¹ := by simp
    _ ≤ (9929 * (31:ℝ)^(r+1)) * (b^r)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    _ = _ := by rw [div_pow, pow_succ]; ring

end FormalDerivativeCollatz.Coupling
