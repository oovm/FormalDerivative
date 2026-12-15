import FormalDerivativeCollatz.CoupledRootMinimum

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- An exact inverse minimum for every admissible budget, with the same
base path and the same first point of contact for all those budgets. -/
theorem root_minimum {n E w : ℕ} (hd : 16 ∣ n+5) (he : 4 ≤ E)
    (hw : 4*n+3 = 3^E*w) :
    let v := 2^E*w-1
    3 ∣ n ∧ 0 < v ∧ v < n ∧ shortcut^[E] v = 4*n+2 ∧
    shortcut^[E+6] v = shortcut^[4] n ∧ oddSteps (E+6) v = 3+E ∧
    ∀ u s : ℕ, shortcut^[s] u = shortcut^[4] n → oddSteps s u ≤ 3+E →
      v ≤ u ∧ (v = u → oddSteps s u = 3+E) := by
  have hn : 3 ∣ n := by
    have h₃ : 3 ∣ 4*n+3 := by rw [hw]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : E ≠ 0)) _
    omega
  obtain ⟨hp,hv,ha⟩ := root_gain he hw
  obtain ⟨d,hd'⟩ : ∃ d : ℕ, n = 11+16*d := ⟨n/16,by omega⟩
  obtain ⟨hs,ho,_⟩ := root_entry d
  obtain ⟨hm,hq⟩ := root_contact d
  rw [← hd'] at hs ho hm
  obtain ⟨ht,hr⟩ := shifted_odd_run E ha
  have hz : shortcut^[E] (2^E*w-1) = 4*n+2 := by omega
  have hz' : shortcut^[E] (2^E*w-1) = 46+64*d := by omega
  refine ⟨hn,hp,hv,hz,?_,?_,?_⟩
  · rw [add_comm E,iterate_add_apply,hz']; exact hm.1
  · rw [oddSteps_concat,hr,hz',hq,add_comm]
  intro u s hu hu'
  by_cases hl : u < n
  · obtain ⟨hh,hc⟩ := hs.root_budget (E := E) hn hl hu (by omega)
    have hve : 2^E*(4*n+3) = 3^E*(2^E*w-1+1) := by rw [ha,hw,mul_left_comm]
    have hx := Nat.le_of_mul_le_mul_left (hve.symm.le.trans hh) (by positivity)
    exact ⟨by omega,fun heq => by rw [← ho]; exact hc (by rw [← heq]; exact hve)⟩
  exact ⟨by omega,by omega⟩

end FormalDerivativeCollatz.Coupling
