import FormalDerivativeSylvester.EulerPureThreshold

/-!
# A missing maximum forces repetition on the same candidate

At exponent one a pure source must itself divide p-1. At arbitrary
exponent a pure source cannot divide p+1 with multiplicity two.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem first_block_target {p a M t k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (hM : M ≠ 0) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (ht : t.Prime) (ht2 : t ≠ 2)
    (hk : t-1 = 2^k) (hd : t ∣ p+1) :
    t ∈ M.primeFactors ∧ ExcludedMax p t := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two hp2
  obtain ⟨H,_,hDH,_,_,hHM⟩ := euler_balance hp (show a+1=2*(v+1) by omega)
    (show 2*(w+1)=p+1 by omega) hpm hσ
  have hn : ¬ t ∣ 2 := fun h => ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h)
  have hD := (ht.dvd_mul.mp (show t ∣ 2*(w+1) by rwa [show 2*(w+1)=p+1 by omega])).resolve_left hn
  refine ⟨Nat.mem_primeFactors.mpr ⟨ht,dvd_trans hD (dvd_trans hDH hHM),hM⟩,
    ht,ht2,⟨k,hk⟩,?_⟩
  intro h
  have := hp.one_lt
  exact hn ((Nat.dvd_add_right h).mp (by rwa [show p-1+2=p+1 by omega]))

/-- No assumption of squarefreeness on either the complete common
factor or its restriction to any set of primes. -/
theorem max_alternative {p a j M t : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (ht : t ∈ M.primeFactors) (hex : ExcludedMax p t)
    (hbound : j.Coprime M ∨ j^3 ≤ p) :
    ∃ u ∈ M.primeFactors, u^2 ∣ (sigma 1 M).gcd M ∧
      ((∃ b : ℕ, sigma 1 (u^M.factorization u) = p^b) ∨
        (¬ ExcludedMax p u ∧ ∃ q ∈ M.primeFactors, ∃ r ∈ M.primeFactors,
          q ≠ r ∧ IsRowMax p M q u ∧ IsRowMax p M r u)) := by
  by_cases hn : ∀ q ∈ M.primeFactors, ¬ ∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b
  · obtain ⟨q,hq,r,hr,hqr,u,hu,hnu,hqu,hru,hd⟩ :=
      max_collision hp (Nat.odd_iff.mpr (by omega)) (by omega) hM hsq hpm hσ ht hex hn
    exact ⟨u,hu,hd,Or.inr ⟨hnu,q,hq,r,hr,hqr,hqu,hru⟩⟩
  push Not at hn
  obtain ⟨q,hq,b,hb⟩ := hn
  have hqp := Nat.prime_of_mem_primeFactors hq
  refine ⟨q,hq,?_,Or.inl ⟨b,hb⟩⟩
  rw [hqp.pow_dvd_iff_le_factorization (Nat.gcd_pos_of_pos_right _
    (Nat.pos_of_ne_zero hM)).ne']
  by_contra! h
  obtain ⟨hd,hlt⟩ := pure_single_threshold hp h5 ha hM ho hsq hpm hσ hq hb (by omega)
  rcases hbound with hc | hs
  · exact hqp.ne_one (Nat.eq_one_of_dvd_coprimes hc hd (Nat.dvd_of_mem_primeFactors hq))
  · exact hlt.not_ge hs

theorem away_from_repeated_plus {p a j M t k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (ht : t.Prime) (ht2 : t ≠ 2) (hk : t-1 = 2^k) (hd : t^2 ∣ p+1)
    (hbound : j.Coprime M ∨ j^3 ≤ p) :
    ∃ u ∈ M.primeFactors, u ≠ t ∧ u^2 ∣ (sigma 1 M).gcd M := by
  obtain ⟨htm,hex⟩ := first_block_target hp (by omega) (Nat.odd_iff.mpr (by omega))
    hM hpm hσ ht ht2 hk (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd)
  obtain ⟨u,hu,hu2,⟨b,hb⟩ | ⟨hne,_⟩⟩ :=
    max_alternative hp h5 ha hM ho hsq hpm hσ htm hex hbound
  · have hup := Nat.prime_of_mem_primeFactors hu
    have hn : u ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hu)
    have hno := pure_no_plus_square hup hn
      (hup.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hu)) hb
    exact ⟨u,hu,fun h => hno (by rwa [h]),hu2⟩
  · exact ⟨u,hu,fun h => hne (by rwa [h]),hu2⟩

end FormalDerivativeSylvester.EulerSupplier
