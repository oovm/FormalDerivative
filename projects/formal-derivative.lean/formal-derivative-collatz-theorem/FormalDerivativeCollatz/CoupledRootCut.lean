import FormalDerivativeCollatz.CoupledShadowDominance

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A target divisible by three has no smaller ancestor, at any depth. -/
theorem triple_root {n u s : ℕ} (hn : 3 ∣ n) (he : shortcut^[s] u = n) :
    u = 2^s*n := by
  have ho : oddSteps s u = 0 := by
    by_contra! h
    have hh := shortcut_unit_of_odd_step (Nat.pos_of_ne_zero h)
    rw [he] at hh
    exact hh (Nat.mod_eq_zero_of_dvd hn)
  rw [← he]
  exact side_pure ho

/-- Stop immediately after the prescribed odd input, before any free halvings. -/
theorem cut_at_odd {s v e : ℕ} (hp : 0 < e) (h : e ≤ oddSteps s v) :
    ∃ p l : ℕ, s = p+l ∧ oddSteps p v = e ∧ e ≤ p ∧ shortcut^[p] v % 3 = 2 := by
  induction s with
  | zero => simp [oddSteps] at h; omega
  | succ s ih =>
    by_cases h' : e ≤ oddSteps s v
    · obtain ⟨p,l,hl,ho,he,hm⟩ := ih h'
      exact ⟨p,l+1,by omega,ho,he,hm⟩
    have hh : oddSteps s v ≤ s := by
      clear h h' ih
      induction s with
      | zero => rfl
      | succ j hj => rw [oddSteps_succ]; omega
    rw [oddSteps_succ] at h
    have hx : shortcut^[s] v % 2 = 1 := by omega
    have he := twice_shortcut (shortcut^[s] v)
    rw [hx,pow_one] at he
    exact ⟨s+1,0,rfl,by rw [oddSteps_succ]; omega,by omega,by rw [iterate_succ_apply']; omega⟩

theorem cut_endpoint_bound (p v : ℕ) :
    2^p*(shortcut^[p] v+1) ≤ 3^oddSteps p v*(v+2^(p-oddSteps p v)) := by
  have h := offset_scaled_upper p v
  rw [Nat.mul_succ,fine_affine,mul_add (3^oddSteps p v),mul_comm (3^oddSteps p v) (2^_)]
  omega

end FormalDerivativeCollatz.Coupling
