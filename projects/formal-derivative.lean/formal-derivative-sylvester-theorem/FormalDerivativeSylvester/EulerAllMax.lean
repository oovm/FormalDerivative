import FormalDerivativeSylvester.EulerPellSquare

/-!
# One witness outside all excluded maxima for every Euler exponent

At a pure base q ≥ 5 the exponent of p is odd by Pell descent. When
q-1 is a power of two this forces q to divide p-1. Base three needs
a separate reciprocity argument.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem pure_base_allowed {p q e b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (he : 0 < e) (hev : Even e) (hb : sigma 1 (q^e) = p^b) :
    ¬ ExcludedMax p q := by
  rintro ⟨_,hq2,⟨k,hk⟩,hn⟩
  have hp1 := hp.one_lt
  by_cases h3 : q = 3
  · subst q
    have hno : ¬ 3 ∣ p := fun h => (show 3 ≠ p by omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
    exact pure_away_three hp hp4 (by omega) Nat.prime_three he hev hb rfl
  have h5 : 5 ≤ q := by
    have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have := hq.one_lt
    omega
  have hbo := pure_odd_power hq h5 he hev hb
  let : Fact q.Prime := ⟨hq⟩
  have hpow : (p : ZMod q)^b = 1 := by
    rw [← Nat.cast_pow, ← hb, sigma_one_apply_prime_pow hq, Finset.sum_range_succ',
      pow_zero, Nat.cast_add, Nat.cast_sum, Nat.cast_one]
    simp [pow_succ]
  have hne : (p : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (show b ≠ 0 by have := Nat.odd_iff.mp hbo; omega)] at hpow
    exact zero_ne_one hpow
  have hc : (q-1).Coprime b := by rw [hk]; exact (Nat.coprime_two_left.mpr hbo).pow_left k
  have h1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne))
    (orderOf_dvd_of_pow_eq_one hpow))
  apply hn
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp1.le, Nat.cast_one, h1, sub_self]

/-- Even if there are many excluded primes, this is one and the same
repeated prime outside the entire set, without an exponent-one assumption. -/
theorem all_max_square {p a j M t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (ht : t ∈ M.primeFactors) (hex : ExcludedMax p t)
    (hbound : j.Coprime M ∨ j^3 ≤ p) :
    ∃ u ∈ M.primeFactors, u^2 ∣ (sigma 1 M).gcd M ∧ ¬ ExcludedMax p u := by
  have hp1 := hp.one_lt
  obtain ⟨u,hu,hd,h⟩ := max_alternative hp (by omega) ha hM ho hsq hpm hσ ht hex hbound
  refine ⟨u,hu,hd,?_⟩
  rcases h with ⟨b,hb⟩ | ⟨hne,_⟩
  · have hup := Nat.prime_of_mem_primeFactors hu
    exact pure_base_allowed hp hp4 hup
      (hup.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hu))
      (Nat.isSquare_iff_even_factorization.mp hsq u hup) hb
  · exact hne

theorem all_plus_square {p a j M t k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (ht : t.Prime) (ht2 : t ≠ 2) (hk : t-1 = 2^k) (hd : t ∣ p+1)
    (hbound : j.Coprime M ∨ j^3 ≤ p) :
    ∃ u ∈ M.primeFactors, u ≠ t ∧ u^2 ∣ (sigma 1 M).gcd M ∧ ¬ ExcludedMax p u := by
  obtain ⟨htm,hex⟩ := first_block_target hp (by omega) (Nat.odd_iff.mpr (by omega))
    hM hpm hσ ht ht2 hk hd
  obtain ⟨u,hu,hu2,hne⟩ := all_max_square hp hp4 ha hM ho hsq hpm hσ htm hex hbound
  exact ⟨u,hu,fun h => hne (by rwa [h]),hu2,hne⟩

end FormalDerivativeSylvester.EulerSupplier
