import FormalDerivativeCollatz.CoupledRunBalance

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem gain_depth (H : ℕ) : ∃ k : ℕ, 2*H*2^(k+1) < 3^(k+1) := by
  suffices hh : ∃ k : ℕ, 2*(H+1)*2^(k+1) < 3^(k+1) by
    obtain ⟨k,hk⟩ := hh
    exact ⟨k,lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hk⟩
  induction H with
  | zero => exact ⟨1,by decide⟩
  | succ H ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+2,?_⟩
    rw [show k+2+1 = k+1+2 by omega,pow_add 2,pow_add 3]
    calc
      _ ≤ 2*(2*(H+1))*(2^(k+1)*2^2) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(H+1)*2^(k+1)*8 := by ring
      _ < 3^(k+1)*8 := Nat.mul_lt_mul_of_pos_right hk (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

/-- The same lengths work for every entry point satisfying the branch conditions. -/
theorem balanced_gain (H : ℕ) :
    ∃ m b a : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ m ∧ b = 2*3^(a-1) ∧
      ∀ u z : ℕ, 0 < u → 2^m ∣ u+1 → shortcut^[m] u = 2^b*z →
        (∀ i ≤ m+b, u ≤ shortcut^[i] u) ∧
        ∃ v : ℕ, 0 < v ∧ oddSteps a v = a ∧ shortcut^[a] v = z ∧ H*(v+1) < u+1 := by
  obtain ⟨k,hk⟩ := gain_depth H
  have ha : k+1 ≤ 2*3^k := by
    clear hk
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  obtain ⟨m,hm,hl,hr⟩ := run_balance (show 0 < 2*3^k by positivity)
  refine ⟨m,2*3^k,k+1,by omega,ha,hm,rfl,?_⟩
  intro u z hu hd he
  obtain ⟨hz,hz'⟩ := balanced_run_endpoint hu hd he hl hr
  refine ⟨run_floor hd he hz,(run_gain_iff (ha.trans hm) hd he H u).mpr ⟨dvd_refl _,?_⟩⟩
  calc
    _ ≤ H*(2^(k+1)*(2*(u+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz'.le)
    _ = 2*H*2^(k+1)*(u+1) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hk (by omega)

end FormalDerivativeCollatz.Coupling
