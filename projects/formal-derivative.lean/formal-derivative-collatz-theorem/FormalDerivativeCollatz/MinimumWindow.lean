import FormalDerivativeCollatz.MatchInvariants

/-! A shared word cancels the marked offsets. At one exceptional step
the incoming ternary divisibility and outgoing binary divisibility
control the same pair of positive integers. -/

namespace FormalDerivativeCollatz
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {x y a b : ℕ → ℕ}

theorem match_endpoint_difference
    (hx : ∀ j, 2^(a j) * x (j+1) = 3*x j+1)
    (hy : ∀ j, 2^(b j) * y (j+1) = 3*y j+1) (k : ℕ)
    (hw : ∀ j < k, a j = b j) :
    2^(∑ j ∈ range k, a j) * y k + 3^k * x 0 =
      2^(∑ j ∈ range k, a j) * x k + 3^k * y 0 := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have h := ih (fun j hj => hw j (by omega))
    have hky := hy k
    rw [← hw k (by omega)] at hky
    rw [sum_range_succ,pow_add,mul_assoc,hky,mul_assoc _ (2 ^ a k),hx k,pow_succ]
    linarith

theorem ternary_before_change
    (hx : ∀ j, 2^(a j) * x (j+1) = 3*x j+1)
    (hy : ∀ j, 2^(b j) * y (j+1) = 3*y j+1) (k : ℕ)
    (hw : ∀ j < k, a j = b j) (hne : x 0 ≠ y 0) :
    2^(a k) * x (k+1) ≠ 2^(b k) * y (k+1) ∧
    2^(a k) * x (k+1) ≡ 2^(b k) * y (k+1) [MOD 3^(k+1)] := by
  have h := match_endpoint_difference hx hy k hw
  let S := ∑ j ∈ range k, a j
  have hm : x k ≡ y k [MOD 3^k] := by
    apply modEq_of_mul_left_cancel ((coprime_two_pow_three S).pow_right k)
    change 2^S * x k % 3^k = 2^S * y k % 3^k
    have he := congrArg (fun n : ℕ => n % 3^k) h
    simpa only [Nat.add_mul_mod_self_left] using he.symm
  rw [hx k, hy k, pow_succ']
  refine ⟨?_,(hm.mul_left' 3).add_right 1⟩
  intro he
  have he' : y k = x k := by omega
  rw [he'] at h
  exact hne (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^k) (Nat.add_left_cancel h))

theorem binary_after_change
    (hx : ∀ j, 2^(a j) * x (j+1) = 3*x j+1)
    (hy : ∀ j, 2^(b j) * y (j+1) = 3*y j+1) (k : ℕ)
    (hw : ∀ j < k, a j = b j) (hlt : x 0 < y 0) :
    ∃ D : ℕ, 0 < D ∧ y 0 = x 0 + 2^(∑ j ∈ range k, a j) * D := by
  have h := match_endpoint_difference hx hy k hw
  let S := ∑ j ∈ range k, a j
  have hm : x 0 ≡ y 0 [MOD 2^S] := by
    apply modEq_of_mul_left_cancel ((coprime_two_pow_three S).pow_right k).symm
    have he := congrArg (fun n : ℕ => n % 2^S) h
    change 3^k * x 0 % 2^S = 3^k * y 0 % 2^S
    simpa only [S,Nat.mul_add_mod_self_left] using he
  obtain ⟨D,hd⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hm
  refine ⟨D,?_,by change y 0 = x 0 + 2^S * D; omega⟩
  by_contra! hzero
  rw [show D = 0 by omega,mul_zero] at hd
  omega

end FormalDerivativeCollatz
