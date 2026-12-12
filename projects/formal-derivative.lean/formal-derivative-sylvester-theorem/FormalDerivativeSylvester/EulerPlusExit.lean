import FormalDerivativeSylvester.EulerOddSquare

/-!
# Every prime in the plus half must have a non-Euler target

This uses the odd exponent of a pure row, not a restriction on q-1
or on the multiplicity of q in the internal part.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem pure_no_plus {p q e j b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (he : 0 < e) (hev : Even e)
    (hd : q ∣ p^j+1) : sigma 1 (q^e) ≠ p^b := by
  intro hb
  have hbo := pure_exponent_odd hp hp4 hq hq2 he hev hb
  have hx : (p : ZMod q)^b = 1 := by
    rw [← Nat.cast_pow, ← hb, sigma_one_apply_prime_pow hq, Finset.sum_range_succ',
      pow_zero, Nat.cast_add, Nat.cast_sum, Nat.cast_one]
    simp [pow_succ]
  have hy := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at hy
  have hh := congrArg (fun x : ZMod q => x^b) (eq_neg_of_add_eq_zero_left hy)
  rw [← pow_mul, mul_comm j b, pow_mul, hx, one_pow, hbo.neg_one_pow] at hh
  have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp hh)
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)

/-- The witness is different from both the source and the Euler prime.
It belongs to the actual common factor of the candidate. -/
theorem plus_exit {p a j M q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ M.primeFactors) (hd : q ∣ p^j+1) :
    ∃ u ∈ M.primeFactors, u ≠ q ∧ u ≠ p ∧ u ∣ (sigma 1 M).gcd M ∧
      IsRowMax p M q u ∧ ¬ ExcludedMax p u := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have he := hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hq)
  have hev := Nat.isSquare_iff_even_factorization.mp hsq q hqp
  obtain ⟨u,hu⟩ := row_max_exists (p := p) (M := M) hqp
    (fun ⟨_,hb⟩ => pure_no_plus hp hp4 hqp hq2 he hev hd hb)
  have hup := Nat.prime_of_mem_primeFactors hu.1
  have hur := Nat.dvd_of_mem_primeFactors hu.1
  have hug := dvd_trans hur (Finset.dvd_prod_of_mem (residual p M) hq)
  rw [residual_product hp (Nat.odd_iff.mpr (by omega : a % 2 = 1)) (by omega) hM hpm hσ] at hug
  have hum := dvd_trans hug (Nat.gcd_dvd_right _ _)
  refine ⟨u,Nat.mem_primeFactors.mpr ⟨hup,hum,hM⟩,?_,?_,hug,hu,
    residual_max_allowed hp hqp hev hu.1 hu.2⟩
  · intro h
    rw [h] at hur
    exact hqp.coprime_iff_not_dvd.mp (sigma_coprime (e := M.factorization q) hqp)
      (dvd_trans hur (Nat.ordCompl_dvd _ _))
  · intro h
    exact hp.coprime_iff_not_dvd.mp hpm (h ▸ hum)

end FormalDerivativeSylvester.EulerSupplier
