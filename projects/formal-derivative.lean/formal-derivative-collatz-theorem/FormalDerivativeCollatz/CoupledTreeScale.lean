import FormalDerivativeCollatz.CoupledTreeCertificate

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Exclusion holds on consecutive odd visits, at any starting offset.
The block length is not fixed by the counting bound. -/
theorem escape_missing_blocks {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : Injective x) (r L N : ℕ) :
    ∃ j ≤ forkLimit r, ∀ d < L, ¬ SmallFork (32^r) (x (N+(j*L+d))) := by
  let f := fun i : ℕ => ∑ k ∈ range (N+i), a k
  have hf : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    unfold f
    rw [← add_assoc, sum_range_succ]
    exact Nat.lt_add_of_pos_right (shortcut_odd_run (ho _) (h _) (ho _)).1
  have he (i : ℕ) : shortcut^[f i] (x 0) = x (N+i) := odd_clock_realization h ho _
  have hh := (odd_orbit_forces_injective h ho hi).injOn
    (s := Set.Iio (f ((forkLimit r+1)*L)))
  obtain ⟨j, hj, hd⟩ := sparse_fork_block (r := r) hh hf L
    (fun i hlt => ⟨hf hlt, by rw [he]; exact Nat.odd_iff.mp (ho _)⟩)
  exact ⟨j, hj, fun d hl => by rw [← he]; exact hd d hl⟩

/-- The sample interval can be much shorter than the excluded source
interval. The ratio improves geometrically in r even with growing L. -/
theorem escape_missing_scale {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hi : Injective x) (r L N : ℕ) :
    ∃ b : ℕ, N ≤ b ∧ b+L ≤ N+76*31^r*L ∧
      ∀ d < L, ∀ v s : ℕ, 0 < v → shortcut^[s] v = 3*x (b+d)+1 → 32^r ≤ v := by
  obtain ⟨j, hj, hd⟩ := escape_missing_blocks h ho hi r L N
  have hr := forkLimit_power r
  have hp : 0 < 31^r := by positivity
  have hb := Nat.mul_le_mul_right L (show j+1 ≤ 76*31^r by omega)
  rw [add_mul, one_mul] at hb
  refine ⟨N+j*L, by omega, by omega, fun d hl v s hv hm => ?_⟩
  rw [add_assoc N] at hm
  exact le_of_not_gt fun hlt => hd d hl ⟨v, s, hv, hlt, hm⟩

end FormalDerivativeCollatz.Coupling
