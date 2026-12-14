import FormalDerivativeCollatz.ShortcutEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The two lifts of a fixed prefix give opposite last signs.
Their exact exponential moment needs no stochastic hypothesis. -/

namespace FormalDerivativeCollatz

open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable def parityTilt (t : ℝ) (k n : ℕ) : ℝ :=
  exp (t*(2*(oddSteps k n:ℝ)-k))

theorem parity_tilt_pair (t : ℝ) (k n : ℕ) :
    parityTilt t (k+1) n + parityTilt t (k+1) (2^k+n) =
      (2*cosh t)*parityTilt t k n := by
  have hh := shortcut_lift k n 1
  rw [mul_one,mul_one,add_comm n] at hh
  have ho : (3 ^ oddSteps k n)%2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  unfold parityTilt
  rw [oddSteps_succ,oddSteps_succ,hh.1,hh.2,Real.cosh_eq]
  have hpair : (shortcut^[k] n)%2 + (shortcut^[k] n + 3^oddSteps k n)%2 = 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one (shortcut^[k] n) with he|he
  · rw [show (shortcut^[k] n + 3^oddSteps k n)%2 = 1 by omega,he]
    push_cast
    rw [show t*(2*((oddSteps k n:ℝ)+0)-(k+1)) = -t+t*(2*(oddSteps k n:ℝ)-k) by ring,
      show t*(2*((oddSteps k n:ℝ)+1)-(k+1)) = t+t*(2*(oddSteps k n:ℝ)-k) by ring,
      exp_add,exp_add]
    ring
  · rw [show (shortcut^[k] n + 3^oddSteps k n)%2 = 0 by omega,he]
    push_cast
    rw [show t*(2*((oddSteps k n:ℝ)+0)-(k+1)) = -t+t*(2*(oddSteps k n:ℝ)-k) by ring,
      show t*(2*((oddSteps k n:ℝ)+1)-(k+1)) = t+t*(2*(oddSteps k n:ℝ)-k) by ring,
      exp_add,exp_add]
    ring

theorem parity_tilt_sum (t : ℝ) (k : ℕ) :
    ∑ n ∈ range (2^k), parityTilt t k n = (2*cosh t)^k := by
  induction k with
  | zero => simp [parityTilt,oddSteps]
  | succ k ih =>
    rw [pow_succ (2:ℕ),mul_two,sum_range_add,← sum_add_distrib]
    simp_rw [parity_tilt_pair]
    rw [← mul_sum,ih,pow_succ']

theorem parity_upper_tail {t : ℝ} (ht : 0 < t) {s : Finset ℕ} {k : ℕ}
    (hs : s ⊆ range (2^k))
    (ho : ∀ n ∈ s, t*k ≤ 2*(oddSteps k n:ℝ)-k) :
    (s.card:ℝ) ≤ (2:ℝ)^k * exp (-(t^2)/2)^k := by
  have hb : (s.card:ℝ)*exp (t^2)^k ≤ (2*exp (t^2/2))^k := by
    calc
      _ = ∑ _n ∈ s, exp ((k:ℝ)*t^2) := by simp [Real.exp_nat_mul]
      _ ≤ ∑ n ∈ s, parityTilt t k n := by
        refine sum_le_sum fun n hn => exp_le_exp.mpr ?_
        nlinarith only [mul_le_mul_of_nonneg_left (ho n hn) ht.le]
      _ ≤ ∑ n ∈ range (2^k), parityTilt t k n :=
        sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (exp_pos _).le
      _ = (2*cosh t)^k := parity_tilt_sum t k
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq t) (by norm_num)) k
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (t^2)^k)
  rw [mul_assoc,← mul_pow,← exp_add,show -(t^2)/2+t^2 = t^2/2 by ring,← mul_pow]
  exact hb

end FormalDerivativeCollatz
