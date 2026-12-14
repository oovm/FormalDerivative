import FormalDerivativeCollatz.RegisterEscape

/-! Two integer inequalities with the same formal input derivative.
The companion Q+1+2n absorbs the rounding bit even on odd steps. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

def frCompanion (s : Register) : ℕ := s.2 + 1 + 2*s.1

theorem frTick_sandwich (s : Register) :
    2*(frTick s).2 ≤ 3^(s.1%2)*s.2 ∧
    3^(s.1%2)*frCompanion s ≤ 2*frCompanion (frTick s) := by
  rcases Nat.mod_two_eq_zero_or_one s.1 with he|he <;>
    simp only [frCompanion,frTick,shortcut,he] <;> norm_num <;> omega

theorem fr_sandwich (s : Register) (k : ℕ) :
    2^k * (frTick^[k] s).2 ≤ 3^(oddSteps k s.1)*s.2 ∧
    3^(oddSteps k s.1)*frCompanion s ≤ 2^k * frCompanion (frTick^[k] s) := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    have h := frTick_sandwich (frTick^[k] s)
    let c := 3 ^ ((frTick^[k] s).1 % 2)
    rw [iterate_succ_apply',oddSteps_succ,← frTick_project s,pow_succ,pow_add]
    constructor
    · calc
        _ ≤ 2^k * (c * (frTick^[k] s).2) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ h.1
        _ = c * (2^k * (frTick^[k] s).2) := by ac_rfl
        _ ≤ c * (3^(oddSteps k s.1)*s.2) := Nat.mul_le_mul_left _ ih.1
        _ = _ := by unfold c; ac_rfl
    · calc
        _ = c * (3^(oddSteps k s.1)*frCompanion s) := by unfold c; ac_rfl
        _ ≤ c * (2^k * frCompanion (frTick^[k] s)) := Nat.mul_le_mul_left _ ih.2
        _ = 2^k * (c * frCompanion (frTick^[k] s)) := by ac_rfl
        _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h.2

theorem crossing_derivative_upper {n k : ℕ} (hn : Odd n)
    (hc : Crossed (frTick^[k] (frStart n))) :
    3^(oddSteps k n) * (15*n+3) ≤ 2^k * (14*shortcut^[k] n+6) := by
  have h := (fr_sandwich (frStart n) k).2
  have ho := Nat.odd_iff.mp hn
  have h1 : 15*n+3 = 6*frCompanion (frStart n) := by simp only [frCompanion,frStart]; omega
  have h2 : 6*frCompanion (frTick^[k] (frStart n)) ≤ 14*shortcut^[k] n+6 := by
    have he : (frTick^[k] (frStart n)).1 = shortcut^[k] n := frTick_project _ _
    unfold Crossed at hc
    unfold frCompanion
    omega
  rw [h1,mul_left_comm]
  apply (Nat.mul_le_mul_left 6 h).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ h2

theorem before_crossing_derivative_lower {n k : ℕ}
    (hc : ¬ Crossed (frTick^[k] (frStart n))) :
    2 * 2^k * shortcut^[k] n < 3 * 3^(oddSteps k n) * n := by
  have h := (fr_sandwich (frStart n) k).1
  have he : (frTick^[k] (frStart n)).1 = shortcut^[k] n := frTick_project _ _
  unfold Crossed at hc
  have hc' : shortcut^[k] n < 3*(frTick^[k] (frStart n)).2 := by omega
  change 2^k * _ ≤ 3^(oddSteps k n)*(n/2) at h
  calc
    _ < 2 * 2^k * (3*(frTick^[k] (frStart n)).2) := Nat.mul_lt_mul_of_pos_left hc' (by positivity)
    _ = 3*2*(2^k * (frTick^[k] (frStart n)).2) := by ring
    _ ≤ 3*2*(3^(oddSteps k n)*(n/2)) := Nat.mul_le_mul_left _ h
    _ = 3*3^(oddSteps k n)*(2*(n/2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end FormalDerivativeCollatz
