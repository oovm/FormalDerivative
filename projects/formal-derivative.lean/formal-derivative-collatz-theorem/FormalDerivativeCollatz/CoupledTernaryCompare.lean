import FormalDerivativeCollatz.CoupledTernaryRemainder

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem ternary_run_compare {n y t a b : ℕ}
    (hd : 3^a ∣ 2^b*y+1) (he : 2^t*(y+1) = 3^t*(n+1)) (ha : 3^a ≤ 2^b*3^t) :
    3^a*(n+1) ≤ 2^a*(2^b*y+1) := by
  have hp := Nat.two_pow_pos b
  by_cases h : a ≤ t
  · have aux (i : ℕ) (hi : a ≤ i) (h₁ : 3^i*(n+1) ≤ 2^i*(y+1)) :
        3^a*(n+1) ≤ 2^a*(y+1) := by
      induction i, hi using Nat.le_induction with
      | base => assumption
      | succ i _ ih =>
        rw [pow_succ' 2 i,pow_succ' 3 i,mul_assoc,mul_assoc] at h₁
        exact ih (by omega)
    have hl := aux t h he.symm.le
    exact hl.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_left y hp) 1))
  · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ a by omega)
    have h₂ : 3^t*n ≤ 2^t*y := by
      rw [Nat.mul_succ,Nat.mul_succ] at he
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
      omega
    have h₃ : 3^a*n ≤ 2^a*(2^b*y) := by
      calc
        _ ≤ 2^b*3^t*n := Nat.mul_le_mul_right _ ha
        _ ≤ 2^b*(2^t*y) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₂
        _ ≤ 2^a*(2^b*y) := by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ ht
    obtain ⟨w,hw⟩ := hd
    have hl : 3^a*n < 3^a*(2^a*w) := by
      rw [mul_left_comm,← hw,Nat.mul_succ]
      have := Nat.two_pow_pos a
      omega
    have hp' := Nat.lt_of_mul_lt_mul_left hl
    rw [hw,mul_left_comm]
    exact Nat.mul_le_mul_left _ hp'

end FormalDerivativeCollatz.Coupling
