import FormalDerivativeCollatz.CoupledRootGap

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Compare all earlier entrances at the same total budget, charging
their shared suffix exactly once. -/
theorem root_previous {n u s E w i : ℕ} (hd : 16 ∣ n+5) (he : 4 ≤ E)
    (hw : 4*n+3 = 3^E*w) (hi : i < 4) (hm : shortcut^[s] u = shortcut^[i] n)
    (hr : oddSteps (s+(4-i)) u ≤ E+3) :
    n ≤ u ∨ 2*(2^E*w-1) < u := by
  obtain ⟨hn,_⟩ := root_minimum hd he hw
  obtain ⟨a,ha⟩ : ∃ a : ℕ, n = 11+16*a := ⟨n/16,by omega⟩
  have ho := (root_entry a).2.1
  rw [← ha] at ho
  have hq := oddSteps_concat n i (4-i)
  rw [show i+(4-i) = 4 by omega,ho] at hq
  rw [oddSteps_concat,hm] at hr
  by_cases h : u < n
  · exact .inr (root_earlier_gap hn hd he hw hi h hm (by omega))
  exact .inl (by omega)

/-- A large enough depth makes the factor-two gap unconditional on u. -/
theorem root_previous_deep {n u s E w i : ℕ} (hd : 16 ∣ n+5) (he : 6 ≤ E)
    (hw : 4*n+3 = 3^E*w) (hi : i < 4) (hm : shortcut^[s] u = shortcut^[i] n)
    (hr : oddSteps (s+(4-i)) u ≤ E+3) :
    2*(2^E*w-1) < u := by
  rcases root_previous hd (by omega : 4 ≤ E) hw hi hm hr with h|h
  · have hh : 8*2^E < 3^E := by
      clear hw hr
      induction E,he using Nat.le_induction with
      | base => decide
      | succ j _ ih => rw [pow_succ 2,pow_succ 3]; omega
    have hp := Nat.mul_le_mul_right w hh.le
    rw [mul_assoc,← hw] at hp
    have := (root_gain (by omega : 4 ≤ E) hw).2.2
    omega
  exact h

end FormalDerivativeCollatz.Coupling
