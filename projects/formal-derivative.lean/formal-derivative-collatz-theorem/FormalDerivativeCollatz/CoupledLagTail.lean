import FormalDerivativeCollatz.CoupledLagLevel
import FormalDerivativeCollatz.OddVisitSeries

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

open Topology
variable {x a : ℕ → ℕ}

/-- A single tail is used for every lag; do not choose a new orbit
    for a later cutoff. -/
noncomputable def lagTail (x : ℕ → ℕ) (i : ℕ) : ℝ :=
  (∑' j, lagError (x j)) - ∑ j ∈ range i, lagError (x j)

theorem lag_tail_step (x : ℕ → ℕ) (i : ℕ) :
    lagTail x i - lagTail x (i+1) = lagError (x i) := by
  unfold lagTail
  rw [sum_range_succ]
  ring

theorem lag_tail_decreases (hp : ∀ i, 0 < x i) : StrictAnti (lagTail x) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  exact sub_pos.mp ((lag_tail_step x i).symm ▸ lag_error_pos (hp i) :
    0 < lagTail x i - lagTail x (i+1))

theorem lag_tail_level (x : ℕ → ℕ) (i d : ℕ) :
    lagLevel x i d = d*binaryAngle + lagTail x i - lagTail x (i+d) := by
  unfold lagLevel lagTail
  rw [sum_range_add]
  ring

theorem lag_error_summable (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) :
    Summable (fun i => lagError (x i)) := by
  have hp (i : ℕ) : 0 < x i := by have := Nat.odd_iff.mp (ho i); omega
  refine Summable.of_nonneg_of_le (fun i => (lag_error_pos (hp i)).le) ?_
    (odd_reciprocal_summable h ho hi)
  intro i
  rw [lag_error_step (hp _) (h i), ← one_div]
  exact (odd_phase_step (hp i) (hp (i+1)) (h i)).2

theorem lag_tail_zero (hs : Summable (fun i => lagError (x i))) :
    Tendsto (lagTail x) atTop (𝓝 0) := by
  unfold lagTail
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' j, lagError (x j))).sub hs.hasSum.tendsto_sum_nat

theorem lag_tail_nonneg (hp : ∀ i, 0 < x i)
    (hs : Summable (fun i => lagError (x i))) (i : ℕ) : 0 ≤ lagTail x i := by
  apply le_of_tendsto (lag_tail_zero hs)
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (lag_tail_decreases hp).antitone hj

end FormalDerivativeCollatz.Coupling
