import FormalDerivativeCollatz.CoupledRunSource

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem odd_arrival_scale {a v z : ℕ} (ho : oddSteps a v = a)
    (he : shortcut^[a] v = z) : 2^a*(z+1) = 3^a*(v+1) := by
  have hm := offset_min a v
  have hh := offset_below_odd v a
  have hf := fine_affine a v
  rw [ho] at hm hf
  rw [he] at hf
  rw [Nat.mul_succ,Nat.mul_succ]
  omega

/-- The cutoff can measure a different point of the orbit from the start of this run. -/
theorem run_gain_iff {m k b u z : ℕ} (hk : k+1 ≤ m) (hd : 2^m ∣ u+1)
    (he : shortcut^[m] u = 2^b*z) (H X : ℕ) :
    (∃ v : ℕ, 0 < v ∧ oddSteps (k+1) v = k+1 ∧ shortcut^[k+1] v = z ∧ H*(v+1) < X+1) ↔
      2*3^k ∣ b ∧ H*(2^(k+1)*(z+1)) < 3^(k+1)*(X+1) := by
  constructor
  · rintro ⟨v,hv,ho,ha,hl⟩
    refine ⟨(run_source_iff hk hd he).mp ⟨v,hv,ho,ha⟩,?_⟩
    rw [odd_arrival_scale ho ha,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hl (by positivity)
  · rintro ⟨hp,hl⟩
    obtain ⟨v,hv,ho,ha⟩ := (run_source_iff hk hd he).mpr hp
    rw [odd_arrival_scale ho ha,mul_left_comm] at hl
    exact ⟨v,hv,ho,ha,Nat.lt_of_mul_lt_mul_left hl⟩

/-- At an admissible halving time the odd source minimizes the starting
value among all paths of at most k+1 steps, with no parity restriction. -/
theorem run_optimal_source {m k b u z : ℕ} (hk : k+1 ≤ m) (hd : 2^m ∣ u+1)
    (he : shortcut^[m] u = 2^b*z) (hp : 2*3^k ∣ b) :
    ∃ v : ℕ, 0 < v ∧ oddSteps (k+1) v = k+1 ∧ shortcut^[k+1] v = z ∧
      ∀ j w : ℕ, j ≤ k+1 → shortcut^[j] w = z → v ≤ w := by
  obtain ⟨v,hv,ho,ha⟩ := (run_source_iff hk hd he).mpr hp
  exact ⟨v,hv,ho,ha,fun _ _ hj hw => exclude_shallow_source (odd_arrival_scale ho ha).symm.le hj hw⟩

theorem LeastMiss.run_height {x i m k b z : ℕ} (hx : LeastMiss x)
    (hk : k+1 ≤ m) (hd : 2^m ∣ shortcut^[i] x+1)
    (he : shortcut^[m] (shortcut^[i] x) = 2^b*z) (hp : 2*3^k ∣ b) :
    3^(k+1)*(x+1) ≤ 2^(k+1)*(z+1) := by
  obtain ⟨v,hv,ho,ha⟩ := (run_source_iff hk hd he).mpr hp
  have hm : shortcut^[k+1] v = shortcut^[b+(m+i)] x := by
    rw [ha,iterate_add_apply,iterate_add_apply,he,shortcut_even_run]
  rw [odd_arrival_scale ho ha]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (hx.common_floor hv hm))

end FormalDerivativeCollatz.Coupling
