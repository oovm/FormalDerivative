import FormalDerivativeSylvester.EulerDirectProduct

/-!
# An exact local cost for a geometric sum with no other prime factor

For S(q,e) = p^b, the order at q of p^b - 1 is exactly one.
Measuring p^(2jb) - 1 from both bases bounds the return at q even
when b is smaller than j.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

private theorem pow_sub_one_order {q x n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : 1 < x) (hd : q ∣ x-1) (hn : n ≠ 0) :
    (x^n-1).factorization q = (x-1).factorization q + n.factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  have hnx : ¬ q ∣ x := by
    intro h
    have hu := (Nat.dvd_add_right hd).mp (show q ∣ x-1+1 by rwa [Nat.sub_add_cancel hx.le])
    exact hq.not_dvd_one hu
  have hl := Nat.multiplicity_pow_sub_pow (hq.odd_of_ne_two hq2) hx hd hnx hn
  rwa [one_pow, ← Nat.factorization_def _ hq, ← Nat.factorization_def _ hq,
    ← Nat.factorization_def _ hq] at hl

private theorem sigma_order {p a : ℕ} (hp : p.Prime) (q : ℕ) :
    (p^(a+1)-1).factorization q =
      (sigma 1 (p^a)).factorization q + (p-1).factorization q := by
  have hg := geom_sum_mul_add (p-1) (a+1)
  rw [Nat.sub_add_cancel hp.one_lt.le, ← sigma_one_apply_prime_pow hp] at hg
  have hp1 := hp.one_lt
  rw [← hg, Nat.add_sub_cancel, Nat.factorization_mul
    (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' (by omega), Finsupp.add_apply]

/-- The term from p-1 is kept because the Euler sum divides it out. -/
theorem pure_return_order {p q e b a j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (ha : a+1 = 2*j) (he : 0 < e)
    (hpow : sigma 1 (q^e) = p^b) :
    (sigma 1 (p^a)).factorization q + (p-1).factorization q ≤
      1 + j.factorization q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hs : p^b = q * sigma 1 (q^k) + 1 := by
    rw [← hpow, sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
      Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    simp only [pow_succ']
  have hz := (sigma_pos 1 _ (pow_ne_zero k hq.ne_zero)).ne'
  have hgt : 1 < p^b := by rw [hs]; exact Nat.lt_add_of_pos_left (Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hz))
  have hb : b ≠ 0 := by intro h; simp [h] at hgt
  have h1 : (p^b-1).factorization q = 1 := by
    rw [hs, Nat.add_sub_cancel, Nat.factorization_mul hq.ne_zero hz, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp (sigma_coprime hq)),
      Nat.Prime.factorization_self hq, add_zero]
  have hdiv : q ∣ p^b-1 := by rw [hs, Nat.add_sub_cancel]; exact dvd_mul_right _ _
  have hq2n : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hl := pow_sub_one_order hq hq2 hgt hdiv (Nat.succ_ne_zero a)
  rw [Nat.succ_eq_add_one, h1, ha, Nat.factorization_mul (by decide : 2 ≠ 0) (by omega : j ≠ 0),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq2n, zero_add,
    ← ha, ← pow_mul, mul_comm b, pow_mul] at hl
  rw [← sigma_order hp q]
  apply le_trans _ hl.le
  have hx := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  by_cases hd : q ∣ p^(a+1)-1
  · rw [pow_sub_one_order hq hq2 hx hd hb]
    exact Nat.le_add_right _ _
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

/-- At exponent two the exceptional norm forces q into p-1,
so the initial unit of multiplicity cannot be used for a return. -/
theorem pure_square_order {p q b a j : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : q.Prime) (hq2 : q ≠ 2) (ha : a+1 = 2*j)
    (hpow : sigma 1 (q^2) = p^b) :
    (sigma 1 (p^a)).factorization q ≤ j.factorization q := by
  have hval : p^b = q*q+q+1 := by
    rw [← hpow, sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ, sq]
    ring
  have hb : Odd b := by
    rcases Nat.even_or_odd b with ⟨k,hk⟩ | ho
    · rw [hk, pow_add] at hval
      rcases le_or_gt (p^k) q with h | h
      · have hu := Nat.mul_self_le_mul_self h
        omega
      · have hu := Nat.mul_self_le_mul_self (show q+1 ≤ p^k by omega)
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hu
        have := hq.pos
        omega
    · exact ho
  have hd := exceptional_base (s := 1) hp h5 hq hb (by simpa using hval)
  have ht := hq.factorization_pos_of_dvd (by omega : p-1 ≠ 0) hd
  have hc := pure_return_order hp hq hq2 ha (by decide : 0 < 2) hpow
  omega

end FormalDerivativeSylvester.EulerSupplier
