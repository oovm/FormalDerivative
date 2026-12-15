import FormalDerivativeCollatz.CoupledTernaryStart

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ternary_run_remainder {n y t a b L : ℕ}
    (he : 2^t*(y+1) = 3^t*(n+1)) (hn : 3^(6*L) ∣ n)
    (ht : t ≤ L) (hd : 3^a ∣ 2^b*y+1) (hb : 2^b < 3^(5*L)) :
    3^a ≤ 2^b*3^t := by
  have hu : 2^t ≤ (3:ℕ)^t := Nat.pow_le_pow_left (by decide) _
  let r := 2^b*(3^t-2^t)+2^t
  have hp : 0 < r := by unfold r; positivity
  have hr : r ≤ 2^b*3^t := by
    have hi := Nat.mul_le_mul_left (2^b) (Nat.sub_add_cancel hu).le
    rw [mul_add] at hi
    have := Nat.le_mul_of_pos_left (2^t) (Nat.two_pow_pos b)
    unfold r
    omega
  have hs : 2^b*3^t < (3:ℕ)^(6*L) := by
    rw [show 6*L = 5*L+L by omega,pow_add]
    exact (Nat.mul_lt_mul_of_pos_right hb (by positivity)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht))
  have h₁ : 2^t*(2^b*y+1) = 2^b*3^t*n+r := by
    have h₂ := congrArg (fun c : ℕ => 2^b*c) he
    have h₃ := congrArg (fun c : ℕ => 2^b*c) (Nat.sub_add_cancel hu)
    unfold r
    linarith only [h₂,h₃]
  have hdiv : 3^min a (6*L) ∣ r := by
    have hleft := (pow_dvd_pow 3 (min_le_left a (6*L))).trans hd
    have hright := (pow_dvd_pow 3 (min_le_right a (6*L))).trans hn
    have hg := dvd_mul_of_dvd_right hleft (2^t)
    rw [h₁] at hg
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hright _)).mp hg
  have hg := (Nat.le_of_dvd hp hdiv).trans hr
  rw [min_def] at hg
  split at hg
  · exact hg
  · exact False.elim (hs.not_ge hg)

end FormalDerivativeCollatz.Coupling
