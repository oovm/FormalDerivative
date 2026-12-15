import FormalDerivativeCollatz.CoupledSharp

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A positive even input loses at least a factor two in the shifted envelope. -/
theorem middle_loss {n : ℕ} (hn : 0 < n) (j : ℕ) :
    2^(j - oddSteps j n) * (2^j * (shortcut^[j] n + 1)) ≤ 3^j * (n+1) := by
  have ho (k : ℕ) : oddSteps k n ≤ k := by
    induction k with
    | zero => simp [oddSteps]
    | succ k ih => rw [oddSteps_succ]; omega
  induction j with
  | zero => simp [oddSteps]
  | succ j ih =>
    let u := shortcut^[j] n
    have hu : 0 < u := shortcut_pos_iterate hn j
    have h : 2^(1-u%2) * (2 * (shortcut u + 1)) ≤ 3*(u+1) := by
      rcases Nat.mod_two_eq_zero_or_one u with he|he <;> simp [shortcut,he] <;> omega
    have he : j+1-oddSteps (j+1) n = j-oddSteps j n + (1-u%2) := by
      rw [oddSteps_succ]; unfold u; have := ho j; omega
    rw [he,pow_add,pow_succ,iterate_succ_apply']
    calc
      _ = (2^(j-oddSteps j n)*2^j) * (2^(1-u%2) * (2*(shortcut u+1))) := by
          unfold u; ring
      _ ≤ (2^(j-oddSteps j n)*2^j) * (3*(u+1)) := Nat.mul_le_mul_left _ h
      _ = 3 * (2^(j-oddSteps j n) * (2^j * (shortcut^[j] n+1))) := by unfold u; ring
      _ ≤ 3*(3^j*(n+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

def pairedLoss (v j : ℕ) : ℕ := oddSteps j v + (j - oddSteps j (9*v-1))

theorem sandwich_loss {v : ℕ} (hv : 0 < v) (j : ℕ) :
    3^oddSteps j v * 2^(j-oddSteps j (9*v-1)) * (shortcut^[j] (9*v-1)+1) ≤
      3^(j+2) * shortcut^[j] v := by
  have h := middle_loss (by omega : 0 < 9*v-1) j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 9*v),← mul_assoc (3^j) 9,show 3^j*9 = 3^(j+2) by ring] at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^j)
  calc
    _ = 3^oddSteps j v * (2^(j-oddSteps j (9*v-1)) *
        (2^j * (shortcut^[j] (9*v-1)+1))) := by ring
    _ ≤ 3^oddSteps j v * (3^(j+2)*v) := Nat.mul_le_mul_left _ h
    _ = 3^(j+2) * (3^oddSteps j v * v) := by ring
    _ ≤ 3^(j+2) * (2^j * shortcut^[j] v) := Nat.mul_le_mul_left _ (side_envelope v j)
    _ = _ := by ring

theorem height_from_loss {v j r : ℕ} (hv : 0 < v) (hh : shortcut^[j] v = 1)
    (hr : r ≤ pairedLoss v j) :
    2^r * (shortcut^[j] (9*v-1)+1) ≤ 3^(j+2) := by
  have h := sandwich_loss hv j
  rw [hh,mul_one] at h
  apply le_trans _ h
  apply Nat.mul_le_mul_right
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  rw [pairedLoss,pow_add] at hu
  exact hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))

theorem paired_loss_mono (v : ℕ) : Monotone (pairedLoss v) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [pairedLoss,pairedLoss,oddSteps_succ,oddSteps_succ]
  omega

end FormalDerivativeCollatz.Coupling
