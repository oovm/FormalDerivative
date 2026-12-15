import FormalDerivativeCollatz.CoupledRootContact

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The cost inequality survives a larger budget. It is strict if fewer
odd steps were used than allowed. -/
theorem ShadowSharp.root_budget {n t c v s E : ℕ} (hs : ShadowSharp n t c)
    (hn : 3 ∣ n) (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v ≤ oddSteps t n+E) :
    2^E*(4*n+3) ≤ 3^E*(v+1) ∧
      (2^E*(4*n+3) = 3^E*(v+1) → oddSteps s v = oddSteps t n+E) := by
  have hh : oddSteps t n < oddSteps s v := lt_of_not_ge fun h => hv.not_ge (hs.minimum he h)
  obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le hh.le
  have h := (hs.root_lower hn hv he he').1
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ E by omega)
  cases a with
  | zero => exact ⟨h,fun _ => he'⟩
  | succ a =>
    rw [pow_add 2,pow_add 3,mul_comm (2^e),mul_comm (3^e),mul_assoc,mul_assoc]
    have hh' := (Nat.mul_le_mul_left (2^(a+1)) h).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide : 2 < 3)
        (by omega : a+1 ≠ 0)) (by positivity : 0 < 3^e*(v+1)))
    exact ⟨hh'.le,fun h' => False.elim (hh'.ne h')⟩

theorem root_gain {n E w : ℕ} (he : 4 ≤ E) (hw : 4*n+3 = 3^E*w) :
    0 < 2^E*w-1 ∧ 2^E*w-1 < n ∧ 2^E*w-1+1 = 2^E*w := by
  have hp : 0 < w := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hw; omega)
  have hh : 4*2^E < 3^E := by
    clear hw
    induction E,he using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ 2,pow_succ 3]; omega
  have hb := Nat.mul_lt_mul_of_pos_right hh hp
  rw [mul_assoc] at hb
  have ht : 16 ≤ 2^E := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have := Nat.le_mul_of_pos_right (2^E) hp
  omega

end FormalDerivativeCollatz.Coupling
