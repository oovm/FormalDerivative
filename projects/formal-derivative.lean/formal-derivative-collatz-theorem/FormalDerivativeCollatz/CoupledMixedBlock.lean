import FormalDerivativeCollatz.CoupledMixedSuffix

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The block starts at 2^k c, and a smaller source cannot reach that block. -/
theorem mixed_block_lower {n v k t c : ℕ}
    (ho : 2^t*(shortcut^[t] n+1) = 3^t*(n+1))
    (he : shortcut^[t+k] v = shortcut^[t] n)
    (hc : 3^t*n = 3^oddSteps (t+k) v*c) :
    2^k*c ≤ v := by
  by_contra! h
  have hu := Nat.mul_lt_mul_of_pos_left (strict_block_endpoint h)
    (by positivity : 0 < 3^oddSteps t (shortcut^[k] v))
  have hl := suffix_comparison ho he
  rw [add_comm t k,oddSteps_concat,pow_add,mul_comm (3^oddSteps k v),mul_assoc] at hc
  exact hu.not_ge (hc ▸ hl)

/-- The only possible input in that block is its lower endpoint. -/
theorem mixed_block_rigid {n v k t c : ℕ} (hv : v < n)
    (ho : 2^t*(shortcut^[t] n+1) = 3^t*(n+1))
    (he : shortcut^[t+k] v = shortcut^[t] n)
    (hc : 3^t*n = 3^oddSteps (t+k) v*c) : False := by
  have hl := mixed_block_lower ho he hc
  have hs : 2^k*3^t < 3^oddSteps (t+k) v := by
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    rw [mul_assoc,hc,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (hl.trans_lt hv) (by positivity)
  have hu : v ≤ 2^k*c := by
    by_contra! hg
    have hi := Nat.mul_le_mul_left (3^oddSteps (t+k) v) (show 2^k*c+1 ≤ v from hg)
    rw [Nat.mul_succ,mul_left_comm _ (2^k),← hc] at hi
    have hr := hi.trans (side_envelope v (t+k))
    rw [he,pow_add,mul_comm (2^t),mul_assoc] at hr
    have ht := Nat.mul_le_mul_left (2^k) ho.le
    rw [Nat.mul_succ,Nat.mul_succ,mul_add,mul_add] at ht
    omega
  have hv' : v = 2^k*c := le_antisymm hu hl
  have ht : shortcut^[t] c = shortcut^[t] n := by
    rwa [hv',iterate_add_apply,shortcut_even_run] at he
  have hh := middle_envelope c t
  rw [ht,ho] at hh
  have ha := Nat.le_of_mul_le_mul_left hh (by positivity)
  have := Nat.le_mul_of_pos_left c (Nat.two_pow_pos k)
  omega

end FormalDerivativeCollatz.Coupling
