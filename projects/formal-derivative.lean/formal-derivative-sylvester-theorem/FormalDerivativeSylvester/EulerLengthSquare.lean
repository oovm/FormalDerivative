import FormalDerivativeSylvester.EulerLengthPair

/-!
# A specified square in the common divisor

One prime in the plus half and the primes congruent to one modulo t
suffice. If t divides p-1 but not a+1, it is absent from the Euler
row, so its full multiplicity in the square must come from G.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem length_square {p a M q t j : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (ht : t.Prime) (ht2 : t ≠ 2) (htp : t ≠ p)
    (hq : q ∈ M.primeFactors) (hplus : q ∣ p^j+1) (hl : t ∣ M.factorization q+1)
    (hret : ∀ r ∈ M.primeFactors, t ∣ r-1 → t ∣ M.factorization r+1) :
    t^2 ∣ (sigma 1 M).gcd M := by
  have hp2 : p ≠ 2 := by omega
  have hM := (Nat.mem_primeFactors.mp hq).2.2
  by_cases h1 : t ∣ p-1
  · by_cases hd : t ∣ a+1
    · exact two_returns_square hp hp2 ha hpm hσ ht htp hret
        (length_pair_euler hp hp2 ha hM hpm hσ ht ht2 h1 hd)
    have htm := length_forces_base hp hp4 ha ho hpm hσ ht ht2 htp hq hplus hl hret
    have hte := ht.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors htm)
    have htev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq t ht)
    have htM : t^2 ∣ M := (ht.pow_dvd_iff_le_factorization hM).mpr (by omega)
    have hn : ¬ t ∣ sigma 1 (p^a) := by
      intro h
      have he : (p : ZMod t) = 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at h1
        exact sub_eq_zero.mp h1
      rw [← ZMod.natCast_eq_zero_iff, sigma_one_apply_prime_pow hp, Nat.cast_sum] at h
      apply hd
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [he] using h
    apply ((ht.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left
    rw [(common_factor hp ha hp2 hpm hσ).2]
    exact dvd_mul_of_dvd_right htM _
  · exact two_returns_square hp hp2 ha hpm hσ ht htp hret
      (length_pair_away hp hp2 ha hpm hσ ht ht2 h1 hq hl hret)

theorem first_plus_source {p a M : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (hM : M ≠ 0) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    ∃ q ∈ M.primeFactors, q ∣ p+1 ∧ q < p := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two (by omega)
  have h1 := hp.one_lt
  obtain ⟨H,_,hDH,_,_,hHM⟩ := euler_balance hp (show a+1=2*(v+1) by omega)
    (show 2*(w+1)=p+1 by omega) hpm hσ
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show w+1 ≠ 1 by omega)
  have hle := Nat.le_of_dvd (Nat.succ_pos w) hd
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,dvd_trans hd (dvd_trans hDH hHM),hM⟩,
    by rw [show p+1 = 2*(w+1) by omega]; exact dvd_mul_of_dvd_right hd _,by omega⟩

theorem common_length_square {p a M t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (ht : t.Prime) (ht2 : t ≠ 2) (htp : t ≠ p)
    (hl : ∀ q ∈ M.primeFactors, t ∣ M.factorization q+1) :
    t^2 ∣ (sigma 1 M).gcd M := by
  obtain ⟨q,hq,hplus,_⟩ := first_plus_source hp hp4 ha hM hpm hσ
  exact length_square (j := 1) hp hp4 ha ho hsq hpm hσ ht ht2 htp hq
    (by simpa using hplus) (hl q hq) (fun r hr _ => hl r hr)

end FormalDerivativeSylvester.EulerSupplier
