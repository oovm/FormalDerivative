import FormalDerivativeSylvester.EulerThirdResidual

/-!
# An obstruction for the Euler prime congruent to two modulo three

Three is forced into M by the first Euler block but cannot be a residual.
With squarefree G, a pure source must therefore exist. Its exponent is
at least four, forcing a square in the half-length at that very source.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem pure_of_third {p a M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (ha : Odd a) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hG : Squarefree ((sigma 1 M).gcd M)) :
    ∃ q ∈ M.primeFactors, ∃ b : ℕ, sigma 1 (q ^ M.factorization q) = p^b := by
  by_contra! hn
  have hn' : ∀ q ∈ M.primeFactors, ¬ ∃ b : ℕ, sigma 1 (q ^ M.factorization q) = p^b :=
    fun q hq ⟨b,hb⟩ => hn q hq b hb
  have h3 : 3 ∈ M.primeFactors := by
    obtain ⟨v,hv⟩ := ha
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨H,_,hd,_,_,hm⟩ := euler_balance hp (show a+1=2*(v+1) by omega)
      (show 2*(k+1)=p+1 by omega) hpm hσ
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
      dvd_trans (by omega : 3 ∣ k+1) (dvd_trans hd hm),hM⟩
  obtain ⟨q,hq,he⟩ := (residual_permutation hp ha (by omega) hM hpm hσ hG hn').1.surjOn h3
  have hqp := Nat.prime_of_mem_primeFactors hq
  have h := residual_eq p M q
  rw [he] at h
  exact no_third_residual hp hp3 hqp (Nat.isSquare_iff_even_factorization.mp hsq q hqp) h.symm

/-- The same q is a pure supplier, divides M and contributes a square to j.
The sharper q^(e-2) divisibility is retained. -/
theorem third_square_cost {p a j M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M)
    (hsq : IsSquare M) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hG : Squarefree ((sigma 1 M).gcd M)) :
    ∃ q ∈ M.primeFactors, ∃ b : ℕ, sigma 1 (q ^ M.factorization q) = p^b ∧
      4 ≤ M.factorization q ∧ q^(M.factorization q - 2) ∣ j ∧ q^2 ∣ j := by
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq,b,hb⟩ := pure_of_third hp h5 hp3 hao hM hsq hpm hσ hG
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
  have ht := (Nat.squarefree_iff_factorization_le_one h0).mp hG q
  have hmul := (common_factor hp hao (by omega) hpm hσ).2
  have hl := (Nat.factorization_le_iff_dvd hM
    (mul_ne_zero (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0)).mpr
    (show M ∣ sigma 1 (p^a) * (sigma 1 M).gcd M by rw [hmul]; exact dvd_mul_left _ _) q
  rw [Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0,
    Finsupp.add_apply] at hl
  have hc := pure_return_order hp hqp hq2 ha he hb
  have hd := (hqp.pow_dvd_iff_le_factorization (by omega : j ≠ 0)).mpr
    (show M.factorization q - 2 ≤ j.factorization q by omega)
  exact ⟨q,hq,b,hb,h4,hd,dvd_trans (pow_dvd_pow _ (by omega)) hd⟩

/-- An exclusion on the original perfect equation, without a no-pure assumption. -/
theorem third_not_squarefree {p a j M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M)
    (hsq : IsSquare M) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hj : Squarefree j) : ¬ Squarefree ((sigma 1 M).gcd M) := by
  intro hG
  obtain ⟨q,hq,_,_,_,_,hd⟩ := third_square_cost hp h5 hp3 ha hM ho hsq hpm hσ hG
  exact Nat.squarefree_iff_prime_squarefree.mp hj q (Nat.prime_of_mem_primeFactors hq)
    (by rwa [← sq])

end FormalDerivativeSylvester.EulerSupplier
