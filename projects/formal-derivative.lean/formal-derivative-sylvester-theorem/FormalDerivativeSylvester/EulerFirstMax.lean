import FormalDerivativeSylvester.EulerMaxAlternative

/-!
# One repeated prime outside every excluded maximum at Euler exponent one

The entire p-part of σ(M) is p. Thus a pure row is equal to p itself,
and its base divides p-1. A mixed collision was already proved to avoid
every excluded maximum with a single shared witness.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem first_pure_base {p M q b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : M ≠ 0) (hpm : p.Coprime M) (hσ : sigma 1 (p*M) = 2*(p*M))
    (hq : q ∈ M.primeFactors) (hb : sigma 1 (q^M.factorization q) = p^b) :
    b = 1 ∧ q ∣ p-1 := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have he := hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hq)
  have hG := (common_factor hp (by decide : Odd 1) hp2 hpm (by simpa using hσ)).1
  rw [pow_one] at hG
  have hd : p^b ∣ sigma 1 M := by
    rw [← hb, isMultiplicative_sigma.multiplicative_factorization _ hM]
    exact Finset.dvd_prod_of_mem (fun r => sigma 1 (r^M.factorization r)) hq
  have hb1 : b = 1 := by
    have hpos : b ≠ 0 := by
      intro hz
      have ht := sigma_gt (one_lt_pow₀ hqp.one_lt he.ne')
      rw [hb,hz,pow_zero] at ht
      exact (Nat.one_le_pow _ _ hqp.pos).not_gt ht
    have hcop := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right (sigma 1 M) M) hpm
    rw [hG] at hd
    have hh := (hp.pow_dvd_iff_le_factorization hp.ne_zero).mp
      ((hcop.pow_left b).dvd_of_dvd_mul_right hd)
    rw [hp.factorization_self] at hh
    omega
  refine ⟨hb1,?_⟩
  rw [hb1,pow_one] at hb
  rw [← hb,sigma_one_apply_prime_pow hqp]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [hk, Finset.sum_range_succ', pow_zero, Nat.add_sub_cancel]
  exact Finset.dvd_sum (fun i _ => dvd_pow_self _ (Nat.succ_ne_zero i))

/-- A single u works against the whole set of excluded targets, whether
the repetition arises at a pure source or in two separate rows. -/
theorem first_max_square {p M t : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p*M) = 2*(p*M))
    (ht : t ∈ M.primeFactors) (hex : ExcludedMax p t) :
    ∃ u ∈ M.primeFactors, u^2 ∣ (sigma 1 M).gcd M ∧ ¬ ExcludedMax p u := by
  obtain ⟨u,hu,hd,h⟩ := max_alternative (a := 1) (j := 1) hp h5 rfl hM ho hsq hpm
    (by simpa using hσ) ht hex (Or.inr (by rw [one_pow]; exact hp.one_lt.le))
  refine ⟨u,hu,hd,?_⟩
  rcases h with ⟨b,hb⟩ | ⟨hne,_⟩
  · exact fun h => h.2.2.2 (first_pure_base hp (by omega) hM hpm hσ hu hb).2
  · exact hne

theorem first_plus_square {p M t k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p*M) = 2*(p*M))
    (ht : t.Prime) (ht2 : t ≠ 2) (hk : t-1 = 2^k) (hd : t ∣ p+1) :
    ∃ u ∈ M.primeFactors, u ≠ t ∧ u^2 ∣ (sigma 1 M).gcd M ∧ ¬ ExcludedMax p u := by
  obtain ⟨htm,hex⟩ := first_block_target hp (by omega) (by decide : Odd 1)
    hM hpm (by simpa using hσ) ht ht2 hk hd
  obtain ⟨u,hu,hu2,hne⟩ := first_max_square hp h5 hM ho hsq hpm hσ htm hex
  exact ⟨u,hu,fun h => hne (by rwa [h]),hu2,hne⟩

end FormalDerivativeSylvester.EulerSupplier
