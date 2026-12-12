import FormalDerivativeSylvester.EulerThirdCollision

/-!
# A local alternative at every pure source

Only the multiplicity of the source itself in the common factor is
relevant. The other primes, including three, may repeat arbitrarily.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem pure_away_three {p q e b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hp3 : p % 3 = 2) (hq : q.Prime) (he : 0 < e) (hev : Even e)
    (hb : sigma 1 (q^e) = p^b) : q ≠ 3 := by
  have hb0 : b ≠ 0 := by
    intro hz
    have ht := sigma_gt (one_lt_pow₀ hq.one_lt he.ne')
    rw [hb,hz,pow_zero] at ht
    exact (Nat.one_le_pow e q hq.pos).not_gt ht
  rintro rfl
  exact plus_no_supply hp hp4 Nat.prime_three (by decide)
    (show 3 ∣ p^1+1 by rw [pow_one]; omega) hev (by rw [hb]; exact dvd_pow_self _ hb0)

theorem pure_thin_cost {p a j M q b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M)
    (hsq : IsSquare M) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ M.primeFactors) (hb : sigma 1 (q^M.factorization q) = p^b)
    (hthin : ((sigma 1 M).gcd M).factorization q ≤ 1) :
    4 ≤ M.factorization q ∧ q^(M.factorization q - 2) ∣ j ∧ q^2 ∣ j ∧ p^3 < j^5 := by
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  have he := hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hq)
  have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq q hqp)
  have hne : M.factorization q ≠ 2 := by
    intro heq
    rw [heq, sigma_one_apply_prime_pow hqp,
      show (∑ i ∈ Finset.range (2+1), q^i) = q^2+q+1 by
        simp [Finset.sum_range_succ]; ring] at hb
    have hd := Nat.eq_one_of_dvd_coprimes ((third_coprime hp hp3 q).pow_right b)
      (dvd_refl _) hb.dvd
    have := hqp.one_lt
    nlinarith
  have h4 : 4 ≤ M.factorization q := by omega
  have h0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
  have ht := hthin
  have hmul := (common_factor hp hao (by omega) hpm hσ).2
  have hl := (Nat.factorization_le_iff_dvd hM
    (mul_ne_zero (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0)).mpr
    (show M ∣ sigma 1 (p^a) * (sigma 1 M).gcd M by rw [hmul]; exact dvd_mul_left _ _) q
  rw [Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0,
    Finsupp.add_apply] at hl
  have hc := pure_return_order hp hqp hq2 ha he hb
  have hd := (hqp.pow_dvd_iff_le_factorization (by omega : j ≠ 0)).mpr
    (show M.factorization q - 2 ≤ j.factorization q by omega)
  refine ⟨h4,hd,dvd_trans (pow_dvd_pow _ (by omega)) hd,?_⟩
  apply pure_large_size hp hqp h4 hb hd (by omega)
  intro h1
  rw [h1,pow_one] at hb
  have hqp1 : q ∣ p-1 := by
    rw [← hb, sigma_one_apply_prime_pow hqp]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hk, Finset.sum_range_succ', pow_zero, Nat.add_sub_cancel]
    exact Finset.dvd_sum (fun i _ => dvd_pow_self _ (Nat.succ_ne_zero i))
  have hu := hqp.factorization_pos_of_dvd (by omega : p-1 ≠ 0) hqp1
  rw [hqp.pow_dvd_iff_le_factorization (by omega : j ≠ 0)]
  omega

end FormalDerivativeSylvester.EulerSupplier
