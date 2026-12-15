import FormalDerivativeCollatz.CoupledEvenAllowance

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem Allowance.entrance {n t : ℕ} (h : Allowance n t) (he : t ≤ oddSteps t n+2) :
    fineOffset t n+2*2^oddSteps t n ≤ 2*3^oddSteps t n := by
  have hb (j : ℕ) : oddSteps j n ≤ j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [oddSteps_succ]; omega
  rcases (show t = oddSteps t n ∨ t = oddSteps t n+1 ∨ t = oddSteps t n+2 by
    have := hb t; omega) with ht|ht|ht
  · have hh := h.1 ht
    rw [← ht] at hh ⊢
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
    omega
  · have hh := h.2.1 ht
    have hq : 2^t = 2*2^oddSteps t n := by
      exact (congrArg (fun j : ℕ => (2:ℕ)^j) ht).trans (pow_succ' _ _)
    omega
  · have hh := h.2.2 ht
    have hq : 2^t = 4*2^oddSteps t n := by
      refine (congrArg (fun j : ℕ => (2:ℕ)^j) ht).trans ?_
      rw [pow_add,mul_comm]; rfl
    omega

theorem sourceCost_two_even {n M t : ℕ} (hd : 3^M ∣ n) (hn : 5 ≤ n)
    (hf : separatedPrefix n t) (he : t ≤ oddSteps t n+2) : SourceCost n t M := by
  induction t with
  | zero => exact sourceCost_all_odd hd rfl
  | succ t ih =>
    have hl (j : ℕ) (hj : j ≤ t+1) : n ≤ shortcut^[j] n := hf.1 ⟨j,by omega⟩
    have hs : separatedPrefix n t :=
      ⟨fun i => hl i.val (by omega),fun i hi => hf.2 ⟨i.val,by omega⟩ (by dsimp; omega)⟩
    have ha := ih hs (by rw [oddSteps_succ] at he; omega)
    cases t with
    | zero => exact sourceCost_single_even hd (by omega) hl (by omega)
    | succ j =>
      have hb := (allowance_of_floor hn hl).entrance he
      rcases Nat.mod_two_eq_zero_or_one (shortcut^[j+1] n) with h|h
      · have h' : shortcut^[j] n % 2 = 1 := by
          by_contra! hne
          have hx : shortcut^[j+1] n % 2 = 1 :=
            hf.2 ⟨j,by omega⟩ (by dsimp; omega) (by dsimp; omega)
          omega
        exact ha.even h' h (hl _ le_rfl)
      · exact ha.odd hd h (hl _ le_rfl) he hb

end FormalDerivativeCollatz.Coupling
