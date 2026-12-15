import FormalDerivativeCollatz.CoupledRootExact

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem odd_predecessor_inj {x y : ℕ} (hx : x%2 = 1) (hy : y%2 = 1)
    (he : shortcut x = shortcut y) : x = y := by
  have ha := twice_shortcut x
  have hb := twice_shortcut y
  rw [hx,pow_one,he] at ha
  rw [hy,pow_one] at hb
  omega

theorem root_first_four {n v E : ℕ} (hn : 3 ∣ n) (hd : 16 ∣ n+5) (hv : v < n)
    (ho : oddSteps E v = E) :
    ∀ i ≤ 4, ∀ a ≤ E, shortcut^[a] v ≠ shortcut^[i] n := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, n = 11+16*d := ⟨n/16,by omega⟩
  let x := 11+16*d
  have hx₀ : x%2 = 1 := by unfold x; omega
  have h₁ : shortcut x = 17+24*d := by unfold x; rw [shortcut]; split <;> omega
  have h₂ : shortcut^[2] x = 26+36*d := by
    rw [iterate_succ_apply',iterate_one,h₁,shortcut]; split <;> omega
  have h₃ : shortcut^[3] x = 13+18*d := by
    rw [iterate_succ_apply',h₂,shortcut]; split <;> omega
  have hx₁ : shortcut x % 2 = 1 := by omega
  have hx₃ : shortcut^[3] x % 2 = 1 := by omega
  have hx₄ : shortcut^[4] x = 20+27*d := (root_entry d).2.2
  have hodd (a : ℕ) (ha : a < E) : shortcut^[a] v % 2 = 1 := by
    have hb (j : ℕ) : oddSteps j v ≤ j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [oddSteps_succ]; omega
    obtain ⟨b,hb'⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ E by omega)
    have hk : oddSteps b (shortcut^[a+1] v) ≤ b := by
      clear hb' ha ho
      induction b with
      | zero => rfl
      | succ j ih => rw [oddSteps_succ]; have := ih; omega
    rw [hb',oddSteps_concat,oddSteps_succ] at ho
    have := hb a
    omega
  have h₀' (a : ℕ) : shortcut^[a] v ≠ x := by
    intro he
    have ht := triple_root hn he
    have := Nat.le_mul_of_pos_left (11+16*d) (Nat.two_pow_pos a)
    omega
  have h₁' (a : ℕ) (ha : a ≤ E) : shortcut^[a] v ≠ shortcut x := by
    cases a with
    | zero => rw [iterate_zero_apply,h₁]; omega
    | succ a =>
      rw [iterate_succ_apply']
      exact fun h => h₀' a (odd_predecessor_inj (hodd a ha) hx₀ h)
  have h₃' (a : ℕ) (ha : a ≤ E) : shortcut^[a] v ≠ shortcut^[3] x := by
    rw [h₃]
    cases a with
    | zero => rw [iterate_zero_apply]; omega
    | succ a =>
      have h := twice_shortcut (shortcut^[a] v)
      rw [hodd a ha,pow_one] at h
      rw [iterate_succ_apply']
      omega
  intro i hi a ha
  change shortcut^[a] v ≠ shortcut^[i] x
  interval_cases i
  · exact h₀' a
  · exact h₁' a ha
  · cases a with
    | zero => rw [iterate_zero_apply,h₂]; omega
    | succ a =>
      rw [iterate_succ_apply',iterate_succ_apply' shortcut 1,iterate_one]
      exact fun h => h₁' a (by omega) (odd_predecessor_inj (hodd a ha) hx₁ h)
  · exact h₃' a ha
  · cases a with
    | zero => rw [iterate_zero_apply,hx₄]; omega
    | succ a =>
      rw [iterate_succ_apply',iterate_succ_apply' shortcut 3]
      exact fun h => h₃' a (by omega) (odd_predecessor_inj (hodd a ha) hx₃ h)

end FormalDerivativeCollatz.Coupling
