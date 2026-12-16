import FormalDerivativeCollatz.CoupledPrefixShared
import FormalDerivativeCollatz.CoupledLateLag

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Discreteness of the powers gives a two-sided gap. Its denominator
    involves only the number of odd steps, never the removed bit count. -/
theorem prefix_integer_gap {g : ℕ} (hg : 0 < g) (z : ℤ) :
    1 / ((3:ℝ)^g+1) ≤ |(z:ℝ) - g*binaryAngle| := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₂' : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  have hn (n : ℕ) : (3:ℕ)^g ≠ 2^n := by
    cases n with
    | zero => exact (one_lt_pow₀ (by decide : 1 < (3:ℕ)) hg.ne').ne'
    | succ n =>
      rw [pow_succ]
      have := Nat.odd_iff.mp (show Odd (3^g) from (by decide : Odd 3).pow)
      omega
  have hh (n : ℕ) := integer_log_gap (by positivity : 0 < (3:ℕ)^g)
    (by positivity : 0 < (2:ℕ)^n) (hn n)
  have hmain : 1 / ((3:ℝ)^g+1) ≤ |(g:ℝ)*log 3 - z*log 2| := by
    by_cases hz : 0 ≤ z
    · have ha := hh z.toNat
      push_cast at ha
      have he : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz
      rw [log_pow,log_pow,he] at ha
      exact ha
    have ha := hh 0
    simp only [pow_zero,Nat.cast_one,log_one,sub_zero,Nat.cast_pow,Nat.cast_ofNat,log_pow,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ g*log 3)] at ha
    have hw : (z:ℝ)*log 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast (show z ≤ 0 by omega)) h₂.le
    exact ha.trans ((show (g:ℝ)*log 3 ≤ g*log 3-z*log 2 by linarith only [hw]).trans
      (le_abs_self _))
  have hid : (g:ℝ)*log 3 - z*log 2 = -((z:ℝ) - g*binaryAngle)*log 2 := by
    unfold binaryAngle
    field_simp
    ring
  rw [hid,abs_mul,abs_neg,abs_of_pos h₂] at hmain
  exact hmain.trans (mul_le_of_le_one_right (abs_nonneg _) h₂')

theorem prefix_valley_scale (g : ℕ) (hg : 0 < g) :
    (g+4)*(3^g+1) ≤ (2:ℕ)^(6*g) := by
  have h₁ : g+4 ≤ (2:ℕ)^(g+2) := by
    have hh : g < 2^g := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have h₂ : (3:ℕ)^g+1 ≤ (2:ℕ)^(2*g+1) := by
    have hh := Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 2^2) g
    rw [← pow_mul] at hh
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^(2*g) := by positivity
    omega
  exact (Nat.mul_le_mul h₁ h₂).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

end FormalDerivativeCollatz.Coupling
