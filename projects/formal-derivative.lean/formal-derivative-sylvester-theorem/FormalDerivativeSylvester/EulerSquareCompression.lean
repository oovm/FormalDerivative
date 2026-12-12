import FormalDerivativeSylvester.EulerBlockBalance
import Mathlib.Data.Nat.Squarefree

/-!
# Testing the least square multiple of an incoming block

For C = d v² with d squarefree, the internal multiplier in C T must be
d times a square. Strictness uses an actual missing divisor, not a bound
on the number of distinct primes.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- A proper scaling misses at least the divisor one. -/
theorem sigma_scaled {n k : ℕ} (hn : n ≠ 0) (hk : 1 < k) :
    sigma 1 n * k < sigma 1 (n*k) := by
  have hk0 : k ≠ 0 := by omega
  let S := n.divisors.image (fun d => d*k)
  have hs : insert 1 S ⊆ (n*k).divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact Nat.one_mem_divisors.mpr (mul_ne_zero hn hk0)
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp ha).1 k,
      mul_ne_zero hn hk0⟩
  have h1 : 1 ∉ S := by
    intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    have hd : k ∣ 1 := ⟨a, by rw [mul_comm, ha]⟩
    exact hk.ne (Nat.eq_one_of_dvd_one hd).symm
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert h1] at h
  unfold S at h
  rw [Finset.sum_image (mul_left_injective₀ hk0).injOn, ← Finset.sum_mul] at h
  rw [sigma_one_apply, sigma_one_apply]
  omega

/-- Minimal square completion by the odd-exponent part. -/
theorem square_remainder {C T v d : ℕ} (h0 : C*T ≠ 0) (hs : IsSquare (C*T))
    (hc : v^2*d = C) (hd : Squarefree d) : ∃ w : ℕ, T = d*w^2 := by
  have hC := left_ne_zero_of_mul h0
  have hT := right_ne_zero_of_mul h0
  have hd0 : d ≠ 0 := by intro h; rw [h,mul_zero] at hc; exact hC hc.symm
  have hv0 : v^2 ≠ 0 := by intro h; rw [h,zero_mul] at hc; exact hC hc.symm
  have he : ∀ q : ℕ, q.Prime → Even (d.factorization q + T.factorization q) := by
    intro q hq
    have hh := Nat.isSquare_iff_even_factorization.mp hs q hq
    rw [Nat.factorization_mul hC hT, Finsupp.add_apply, ← hc,
      Nat.factorization_mul hv0 hd0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, Nat.even_iff] at hh
    rw [Nat.even_iff]
    omega
  have hdT : d ∣ T := by
    apply (Nat.factorization_prime_le_iff_dvd hd0 hT).mp
    intro q hq
    have := (Nat.squarefree_iff_factorization_le_one hd0).mp hd q
    have := Nat.even_iff.mp (he q hq)
    omega
  have hw : IsSquare (T/d) := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro q hq
    rw [Nat.factorization_div hdT, Finsupp.tsub_apply, Nat.even_iff]
    have := Nat.even_iff.mp (he q hq)
    omega
  obtain ⟨w,hw⟩ := hw
  exact ⟨w, by rw [sq, ← hw, Nat.mul_div_cancel' hdT]⟩

/-- Exact equality characterizes the least square, and the failure of
the inequality rules out every possible internal multiplier. -/
theorem strict_compression {C T V v d : ℕ} (h0 : C*T ≠ 0) (hs : IsSquare (C*T))
    (hc : v^2*d = C) (hd : Squarefree d) (he : sigma 1 (C*T) = V*T) :
    (∃ w : ℕ, T = d*w^2) ∧ sigma 1 (C*d) ≤ V*d ∧
    (sigma 1 (C*d) = V*d ↔ T = d) := by
  have hw := square_remainder h0 hs hc hd
  refine ⟨hw, ?_⟩
  by_cases ht : T = d
  · subst T
    exact ⟨he.le, iff_of_true he rfl⟩
  obtain ⟨w,hw⟩ := hw
  have hne : w^2 ≠ 0 := by
    intro h
    rw [hw,h,mul_zero,mul_zero] at h0
    contradiction
  have h1 : 1 < w^2 := by
    by_contra! h
    apply ht
    rw [hw, show w^2 = 1 by omega, mul_one]
  have hcd : C*d ≠ 0 := left_ne_zero_of_mul
    (show C*d*w^2 ≠ 0 by rw [mul_assoc, ← hw]; exact h0)
  have hlt := sigma_scaled hcd h1
  rw [mul_assoc C, ← hw, he, hw, ← mul_assoc V] at hlt
  have h := Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨h.le, iff_of_false h.ne ht⟩

end FormalDerivativeSylvester.EulerSupplier
