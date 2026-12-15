import FormalDerivativeCollatz.CoupledEntranceRigid

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A previously established bound can only fail at a genuinely different entrance. -/
def SourceCost (n t M : ℕ) : Prop :=
  ∀ v < n, ∀ s : ℕ, shortcut^[s] v = shortcut^[t] n →
    oddSteps t n + M < oddSteps s v

theorem SourceCost.odd {n t M : ℕ} (h : SourceCost n (t+1) M)
    (h₃ : 3^M ∣ n) (ho : shortcut^[t+1] n % 2 = 1)
    (hf : n ≤ shortcut^[t+2] n)
    (ht : t+2 ≤ oddSteps (t+2) n+2)
    (hu : fineOffset (t+2) n+2*2^oddSteps (t+2) n ≤ 2*3^oddSteps (t+2) n) :
    SourceCost n (t+2) M := by
  intro v hv s he
  have aux (j : ℕ) (hj : shortcut^[j] v = shortcut^[t+1] n) :
      oddSteps (t+2) n + M < oddSteps (j+1) v := by
    have hl := h v hv j hj
    rw [oddSteps_succ (t+1) n,oddSteps_succ j v,hj]
    omega
  match s with
  | 0 => rw [iterate_zero_apply] at he; omega
  | 1 =>
    rw [iterate_one,iterate_succ_apply'] at he
    have hs : 2*shortcut (shortcut^[t+1] n) = 3*shortcut^[t+1] n+1 := by
      rw [twice_shortcut,ho]; simp
    have hx := twice_shortcut v
    rw [he] at hx
    rw [iterate_succ_apply'] at hf
    rcases Nat.mod_two_eq_zero_or_one v with h'|h' <;> rw [h'] at hx <;> simp only [pow_zero,pow_one,one_mul,add_zero] at hx
    · omega
    · exact aux 0 (by rw [iterate_zero_apply]; omega)
  | s+2 =>
    rw [iterate_succ_apply' shortcut (t+1)] at he
    rcases split_entrance ho he with hm|hm
    · exact aux (s+1) hm
    · rw [← iterate_succ_apply' shortcut (t+1) n] at hm
      exact alternate_entrance_cost hv h₃ ht hu hm

theorem SourceCost.even {n t M : ℕ} (h : SourceCost n (t+1) M)
    (ho : shortcut^[t] n % 2 = 1) (he : shortcut^[t+1] n % 2 = 0)
    (hf : n ≤ shortcut^[t+2] n) : SourceCost n (t+2) M := by
  intro v hv s hs
  have hx := twice_shortcut (shortcut^[t] n)
  rw [ho,pow_one,← iterate_succ_apply' shortcut t n] at hx
  have hy := twice_shortcut (shortcut^[t+1] n)
  rw [he,pow_zero,one_mul,add_zero,← iterate_succ_apply' shortcut (t+1) n] at hy
  change 2*shortcut^[t+2] n = shortcut^[t+1] n at hy
  change 2*shortcut^[t+1] n = 3*shortcut^[t] n+1 at hx
  cases s with
  | zero => rw [iterate_zero_apply] at hs; omega
  | succ s =>
    have hz := twice_shortcut (shortcut^[s] v)
    rw [← iterate_succ_apply' shortcut s v,hs] at hz
    have hu : shortcut^[s] v = shortcut^[t+1] n := by
      rcases Nat.mod_two_eq_zero_or_one (shortcut^[s] v) with hh|hh <;>
        rw [hh] at hz <;> simp only [pow_zero,pow_one,one_mul,add_zero] at hz <;> omega
    have := h v hv s hu
    rw [oddSteps_succ (t+1) n,oddSteps_succ s v,hu,he]
    omega

end FormalDerivativeCollatz.Coupling
