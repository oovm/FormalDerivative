import FormalDerivativeCollatz.CoupledSingleEven

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A normalized shifted offset is constant on odd steps. Its increment
    at an even input after r odd steps is exactly 2^t / 3^r. -/
def Allowance (n t : ℕ) : Prop :=
  (t = oddSteps t n → fineOffset t n + 2^t ≤ 3^oddSteps t n) ∧
  (t = oddSteps t n + 1 → 9*(fineOffset t n + 2^t) ≤ 13*3^oddSteps t n) ∧
  (t = oddSteps t n + 2 → fineOffset t n + 2^t ≤ 2*3^oddSteps t n)

theorem Allowance.odd {n t : ℕ} (h : Allowance n t) (ho : shortcut^[t] n % 2 = 1) :
    Allowance n (t+1) := by
  unfold Allowance
  rw [oddSteps_succ,ho,fineOffset,ho,pow_one,mul_one,pow_succ' 2 t,pow_succ' 3 (oddSteps t n)]
  exact ⟨fun e => by have := h.1 (by omega); omega,
    fun e => by have := h.2.1 (by omega); omega,fun e => by have := h.2.2 (by omega); omega⟩

theorem Allowance.even {n t : ℕ} (h : Allowance n t) (hn : 5 ≤ n)
    (ho : shortcut^[t] n % 2 = 0) (hf : n ≤ shortcut^[t+1] n) :
    Allowance n (t+1) := by
  have hl := Nat.mul_le_mul_left (2^(t+1)) hf
  rw [fine_affine,oddSteps_succ,ho,add_zero,fineOffset,ho,pow_zero,one_mul,mul_zero,
    add_zero,pow_succ' 2 t] at hl
  have hu (i : ℕ) : oddSteps i n ≤ i := by
    induction i with
    | zero => rfl
    | succ i hi => rw [oddSteps_succ]; omega
  have ht := hu t
  unfold Allowance
  rw [oddSteps_succ,ho,add_zero,fineOffset,ho,pow_zero,one_mul,mul_zero,add_zero,pow_succ' 2 t]
  refine ⟨by omega,?_,?_⟩
  · intro he
    have hb := h.1 (by omega)
    have hh : oddSteps t n = t := by omega
    rw [hh] at hl hb ⊢
    have hr : 2 ≤ t := by
      by_contra! hg
      interval_cases t <;> norm_num at hl hb <;> omega
    have aux (j : ℕ) (hj : 2 ≤ j) : 9*2^j ≤ 4*3^j := by
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ j _ ih => rw [pow_succ' 2 j,pow_succ' 3 j]; omega
    have := aux t hr
    omega
  · intro he
    have hh : t = oddSteps t n + 1 := by omega
    have hb := h.2.1 hh
    generalize hr : oddSteps t n = r at hh hb hl ⊢
    rw [hh] at hb hl ⊢
    have hm : 4 ≤ r := by
      by_contra! hg
      interval_cases r <;> norm_num at hl hb <;> omega
    have aux (j : ℕ) (hj : 4 ≤ j) : 9*2^(j+1) ≤ 5*3^j := by
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ j _ ih => rw [pow_succ' 2 (j+1),pow_succ' 3 j]; omega
    have := aux r hm
    omega

theorem allowance_of_floor {n t : ℕ} (hn : 5 ≤ n) (hf : ∀ j ≤ t, n ≤ shortcut^[j] n) :
    Allowance n t := by
  induction t with
  | zero => simp [Allowance,oddSteps,fineOffset]
  | succ t ih =>
    have h := ih (fun j hj => hf j (by omega))
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[t] n) with h'|h'
    · exact h.even hn h' (hf _ le_rfl)
    · exact h.odd h'

end FormalDerivativeCollatz.Coupling
