import FormalDerivativeSylvester.EulerPlusSplit

/-!
# A composite plus length requires a pure source in the same square

A nontrivial splitting leaves too many factors for the permutation
of the support. The missing row must come from a prime dividing j.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem composite_plus_needs_pure {p a j M q d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hG : Squarefree ((sigma 1 M).gcd M))
    (hq : q ∈ M.primeFactors) (hd : q ∣ p^d+1) (hc : ¬ (M.factorization q+1).Prime) :
    ∃ r ∈ M.primeFactors, r ≠ q ∧ r ∣ j ∧ p < j^3 ∧
      (∃ b : ℕ, sigma 1 (r^M.factorization r) = p^b) ∧ ∀ i : ℕ, ¬ r ∣ p^i+1 := by
  obtain ⟨hqp,hqd,hM⟩ := Nat.mem_primeFactors.mp hq
  have hq2 : q ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hqd
  have hp1 := hp.one_lt
  have hpure : ∃ r ∈ M.primeFactors, ∃ b : ℕ, sigma 1 (r^M.factorization r) = p^b := by
    by_contra! hn
    have hperm := (residual_permutation hp (Nat.odd_iff.mpr (by omega)) (by omega)
      hM hpm hσ hG (fun r hr ⟨b,hb⟩ => hn r hr b hb)).1
    have hr : residual p M q ∈ M.primeFactors := hperm.mapsTo hq
    exact hc (prime_residual_length hp hp4 hqp hq2 hd
      (hqp.factorization_pos_of_dvd hM hqd) (Nat.isSquare_iff_even_factorization.mp hsq q hqp)
      (Nat.prime_of_mem_primeFactors hr))
  obtain ⟨r,hr,b,hb⟩ := hpure
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hr2 : r ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hrd
  have hno : ∀ i : ℕ, ¬ r ∣ p^i+1 := fun _ h =>
    pure_no_plus hp hp4 hrp hr2 (hrp.factorization_pos_of_dvd hM hrd)
      (Nat.isSquare_iff_even_factorization.mp hsq r hrp) h hb
  have h0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
  obtain ⟨hj,hlt⟩ := pure_single_threshold hp (by omega) ha hM ho hsq hpm hσ hr hb
    ((Nat.squarefree_iff_factorization_le_one h0).mp hG r)
  exact ⟨r,hr,fun h => hno d (by rwa [h]),hj,hlt,⟨b,hb⟩,hno⟩

theorem plus_length_prime_of_thin {p a j M q d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hG : Squarefree ((sigma 1 M).gcd M))
    (hq : q ∈ M.primeFactors) (hd : q ∣ p^d+1)
    (hbound : j.Coprime M ∨ j^3 ≤ p) : (M.factorization q+1).Prime := by
  by_contra hc
  obtain ⟨r,hr,_,hj,hlt,_⟩ := composite_plus_needs_pure hp hp4 ha ho hsq hpm hσ hG hq hd hc
  rcases hbound with h | h
  · exact (Nat.prime_of_mem_primeFactors hr).ne_one
      (Nat.eq_one_of_dvd_coprimes h hj (Nat.dvd_of_mem_primeFactors hr))
  · exact hlt.not_ge h

end FormalDerivativeSylvester.EulerSupplier
