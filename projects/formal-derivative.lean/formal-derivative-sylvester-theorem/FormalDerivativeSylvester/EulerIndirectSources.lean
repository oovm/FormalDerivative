import FormalDerivativeSylvester.EulerIndirect

/-!
# Actual odd contributions from the common residual square

The two coordinates of the reduced numerator are witnessed by prime
powers of the same R. Their witnesses need not be distinct.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- Evaluate the product rule at a single prime and detect one odd summand. -/
theorem odd_source {R t : ℕ} (hr : R ≠ 0) (ht : Odd ((sigma 1 R).factorization t)) :
    ∃ r ∈ R.primeFactors, Odd ((sigma 1 (r ^ R.factorization r)).factorization t) := by
  have hp : sigma 1 R = ∏ r ∈ R.primeFactors, sigma 1 (r ^ R.factorization r) :=
    isMultiplicative_sigma.multiplicative_factorization _ hr
  have hz : ∀ r ∈ R.primeFactors, sigma 1 (r ^ R.factorization r) ≠ 0 :=
    fun r h => (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)).ne'
  by_contra! he
  have hprod : (∏ r ∈ R.primeFactors, sigma 1 (r ^ R.factorization r)) ≠ 0 ∧
      Even ((∏ r ∈ R.primeFactors, sigma 1 (r ^ R.factorization r)).factorization t) := by
    apply Finset.prod_induction _ (fun n : ℕ => n ≠ 0 ∧ Even (n.factorization t))
    · intro x y hx hy
      refine ⟨mul_ne_zero hx.1 hy.1, ?_⟩
      rw [Nat.factorization_mul hx.1 hy.1, Finsupp.add_apply]
      exact hx.2.add hy.2
    · simp
    · exact fun r h => ⟨hz r h, he r h⟩
  rw [hp] at ht
  exact Nat.not_odd_iff_even.mpr hprod.2 ht


private theorem numerator_order {R p : ℕ} (hp : p.Prime) (hc : p.Coprime (2*R)) :
    (numerator R).factorization p = (sigma 1 R).factorization p := by
  have hn := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right
    (Nat.gcd_dvd_right (sigma 1 R) (2*R)) hc)
  unfold numerator
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, tsub_zero]

/-- A single pair of witnesses in R for the two odd coordinates. -/
theorem indirect_sources {p a j M : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hj : Odd j) (ha : a+1 = 2*j) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    ∃ q e R r t : ℕ, q.Prime ∧ q % 4 = 3 ∧ M = q^e * R ∧ q.Coprime R ∧
      q ∣ p^j+1 ∧ ¬ p ∣ sigma 1 (q^e) ∧
      r ∈ R.primeFactors ∧ Odd ((sigma 1 (r ^ R.factorization r)).factorization q) ∧
      t ∈ R.primeFactors ∧ Odd ((sigma 1 (t ^ R.factorization t)).factorization p) := by
  obtain ⟨q,e,R,s,k,hq,hq4,hR,hqr,_,hs,hk,_,hsq',hkq,hn,hu,_⟩ :=
    indirect_return hp hp8 hj ha hM hsq hpm hσ
  have hr : R ≠ 0 := by intro h; rw [hR,h,mul_zero] at hM; contradiction
  have hqpos : 1 ≤ (p^j+1).factorization q := by
    rw [← hsq']; have := Nat.odd_iff.mp hs; omega
  have hd := (hq.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr hqpos
  have hpr := Nat.Coprime.of_dvd_right (show R ∣ M by rw [hR]; exact dvd_mul_left _ _) hpm
  have hp2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have hpq := (Nat.coprime_primes hp hq).mpr (by omega)
  have hpo : Odd ((sigma 1 R).factorization p) := by
    rw [← numerator_order hp (hp2.mul_right hpr), hu,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (hpq.pow_right k)), add_zero]
    rw [Nat.odd_iff]
    omega
  obtain ⟨r,hrm,hrq⟩ := odd_source hr (show Odd ((sigma 1 R).factorization q) by rwa [← hkq])
  obtain ⟨t,htm,htp⟩ := odd_source hr hpo
  exact ⟨q,e,R,r,t,hq,hq4,hR,hqr,hd,hn,hrm,hrq,htm,htp⟩

end FormalDerivativeSylvester.EulerSupplier
