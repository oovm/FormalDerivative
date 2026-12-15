import FormalDerivativeCollatz.CoupledEntranceStep

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem sourceCost_all_odd {n M t : ℕ} (hd : 3^M ∣ n) (he : oddSteps t n = t) :
    SourceCost n t M := by
  have h (j : ℕ) (hj : oddSteps j n = j) : 2^j ∣ n+1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hb (i : ℕ) : oddSteps i n ≤ i := by
        induction i with
        | zero => rfl
        | succ i hh => rw [oddSteps_succ]; omega
      rw [oddSteps_succ] at hj
      have := hb j
      obtain ⟨w,hw⟩ := ih (by omega)
      have hx := (shifted_odd_run j hw).1
      have ht : 2 ∣ 3^j*w := by omega
      obtain ⟨z,hz⟩ := ((by decide : Nat.Coprime 2 3).pow_right j).dvd_of_dvd_mul_left ht
      exact ⟨z,by rw [hw,hz,pow_succ,mul_assoc]⟩
  intro v hv s hs
  rw [he]
  exact (mixed_source_cost hd (h t he) hv hs).1

theorem sourceCost_single_even {n M t : ℕ} (hd : 3^M ∣ n) (hn : 0 < n)
    (hf : ∀ j ≤ t, n ≤ shortcut^[j] n) (he : t ≤ oddSteps t n+1) : SourceCost n t M := by
  have hle (j : ℕ) : oddSteps j n ≤ j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [oddSteps_succ]; omega
  induction t with
  | zero => exact sourceCost_all_odd hd rfl
  | succ j ih =>
    cases j with
    | zero =>
      have hh := hf 1 le_rfl
      rw [iterate_one,shortcut] at hh
      have h₁ : n%2 = 1 := by split at hh <;> omega
      apply sourceCost_all_odd hd
      simp [oddSteps,h₁]
    | succ j =>
      change j+2 ≤ oddSteps (j+2) n+1 at he
      have ha : j+1 ≤ oddSteps (j+1) n+1 := by
        rw [oddSteps_succ] at he
        omega
      have hi := ih (fun i h => hf i (by omega)) ha
      rcases Nat.mod_two_eq_zero_or_one (shortcut^[j+1] n) with h|h
      · have hb := hle j
        rw [oddSteps_succ,h,oddSteps_succ] at he
        exact hi.even (by omega) h (hf _ le_rfl)
      · apply hi.odd hd h (hf _ le_rfl) (by omega)
        have hb := offset_scaled_upper (j+2) n
        rcases (show oddSteps (j+2) n = j+2 ∨ oddSteps (j+2) n = j+1 by
          have := hle (j+2); omega) with hh|hh
        · rw [hh,Nat.sub_self,pow_zero,one_mul] at hb
          rw [hh]
          have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (j+2)
          omega
        · rw [hh,show j+2-(j+1) = 1 by omega,pow_one,pow_succ' 2 (j+1)] at hb
          rw [hh]
          exact hb

end FormalDerivativeCollatz.Coupling
