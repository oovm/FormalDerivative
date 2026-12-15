import FormalDerivativeCollatz.CoupledSpectrumMultiplicity

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Ranks are measured in the actual positive integers in the fiber,
starting at zero. -/
def LowRank (S : Set ℕ) (v a z : ℕ) : Prop :=
  (earlierSources S v a z).card < 2 ^ Nat.log (32^32) v

theorem low_rank_reciprocal {A : Finset ℕ} {S : Set ℕ} (hs : ForwardSpine S)
    {a z : ℕ → ℕ} (he : ∀ i ∈ A, FirstEntry S i (a i) (z i)) (hp : ∀ i ∈ A, 0 < i)
    (hl : ∀ i ∈ A, LowRank S i (a i) (z i)) :
    ∑ i ∈ A, (i:ℝ)⁻¹ ≤ 9929*31^32 / (1 - (2*31^32)/32^32) := by
  have hb : 1 < (32:ℕ)^32 := by decide
  have hq : (2*31^32:ℝ)/32^32 < 1 := by norm_num
  have hpos : 0 ≤ (2*31^32:ℝ)/32^32 := by positivity
  have hg := (summable_geometric_of_lt_one hpos hq).mul_left (9929*31^32)
  have hB : (∑' r : ℕ, (9929*31^32) * ((2*31^32:ℝ)/32^32)^r) =
      9929*31^32 / (1 - (2*31^32:ℝ)/32^32) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hpos hq, div_eq_mul_inv (9929*31^32)]
  rw [← hB]
  refine shell_sum_bound A id hb hg (fun _ => by positivity) ?_ hp
  intro r C hc hu
  have hh := low_rank_block hs (A := C) (a := a) (z := z) (fun i hi => he i (hc hi))
    (fun i hi => hp i (hc hi)) r (fun i hi => (hu i hi).2) (by
      intro i hi
      have hu' : i < (32^32)^(r+1) := (hu i hi).2
      have hlog := Nat.log_lt_of_lt_pow (hp i (hc hi)).ne' hu'
      exact (hl i (hc hi)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  calc
    _ ≤ ∑ _i ∈ C, (((32:ℝ)^32)^r)⁻¹ := by
      apply sum_le_sum
      intro i hi
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show (32^32)^r ≤ i from (hu i hi).1)
    _ = C.card * (((32:ℝ)^32)^r)⁻¹ := by simp
    _ ≤ ((9929*31^32:ℝ) * (2*31^32)^r) * (((32:ℝ)^32)^r)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    _ = _ := by rw [div_pow]; ring

end FormalDerivativeCollatz.Coupling
