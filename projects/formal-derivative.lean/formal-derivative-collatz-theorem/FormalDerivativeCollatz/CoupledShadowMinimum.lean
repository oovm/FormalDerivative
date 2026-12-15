import FormalDerivativeCollatz.CoupledShadowPrefix

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ShadowSharp.minimum {n t c v s : ℕ} (h : ShadowSharp n t c)
    (he : shortcut^[s] v = shortcut^[t] n) (hr : oddSteps s v ≤ oddSteps t n) : n ≤ v := by
  obtain ⟨hc,hd,hq⟩ := h
  rw [← he] at hd hq
  have hh := shadow_odd_budget hc hd hr
  rw [hq] at hh
  have hw : 0 < shadowWeight c := by
    unfold shadowWeight
    exact lt_of_lt_of_le (by positivity : 0 < c^2) (Nat.le_add_right _ _)
  have hl := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hh hw) (by positivity)
  nlinarith

/-- The same start is optimal at *every* prefix. There is no restriction on
the number of even steps taken by a competing path. -/
theorem shadow_prefix_minimum {n k t : ℕ} (hd : 8^k ∣ n+5) (ht : t ≤ 3*k) :
    n ≤ shortcut^[t] n ∧
      ∀ v s : ℕ, v < n → shortcut^[s] v = shortcut^[t] n → oddSteps t n < oddSteps s v := by
  obtain ⟨c,_,hc⟩ := shadow_prefix hd ht
  exact ⟨hc.minimum (s := 0) rfl (by simp [oddSteps]),
    fun _ _ hv he => lt_of_not_ge fun hr => hv.not_ge (hc.minimum he hr)⟩

/-- An exact minimizer among all inverse branches of a prescribed odd budget. -/
theorem shadow_target_minimum {k z w : ℕ} (hz : 0 < z) (he : z+5 = 9^k*w) :
    ∃ n : ℕ, 0 < n ∧ n+5 = 8^k*w ∧ shortcut^[3*k] n = z ∧ oddSteps (3*k) n = 2*k ∧
      ∀ v s : ℕ, shortcut^[s] v = z → oddSteps s v ≤ 2*k → n ≤ v := by
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro h; simp [h] at he)
  have hp : 5 < 8^k*w := by
    cases k with
    | zero => simpa using (show 5 < w by simpa using (show 5 < 9^0*w by omega))
    | succ k =>
      have hh : 8 ≤ 8^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 8) (by omega : 1 ≤ k+1)
      exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hw)
  let n := 8^k*w-5
  have hn : n+5 = 8^k*w := Nat.sub_add_cancel hp.le
  obtain ⟨hs,_,ha,hr⟩ := shadow_turns (n := n) (k := k) ⟨w,hn⟩ k le_rfl
  rw [hn,mul_left_comm (9^k),← he] at ha
  have hm : shortcut^[3*k] n = z := Nat.add_right_cancel
    (Nat.eq_of_mul_eq_mul_left (by positivity) ha)
  refine ⟨n,by omega,hn,hm,hr,?_⟩
  intro v s hv ho
  exact hs.minimum (hv.trans hm.symm) (ho.trans_eq hr.symm)

theorem LeastMiss.shadow_height {x : ℕ} (hx : LeastMiss x) (t k : ℕ)
    (hd : 9^k ∣ shortcut^[t] x+5) : 9^k*(x+5) ≤ 8^k*(shortcut^[t] x+5) := by
  obtain ⟨w,hw⟩ := hd
  obtain ⟨n,hn,he,hm,_⟩ := shadow_target_minimum (shortcut_pos_iterate hx.pos t) hw
  rw [hw,mul_left_comm (8^k),← he]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hx.common_floor hn hm) _)

end FormalDerivativeCollatz.Coupling
