import FormalDerivativeSylvester.EulerStrideBudget

/-!
# An obstruction to composite length anywhere in the square

A pure row need not be the one with composite length. In the absence
of pure rows the original composite source itself must divide j to
at least the fourth power.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem composite_length_alternative {p a j M q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hG : Squarefree ((sigma 1 M).gcd M))
    (hq : q ∈ M.primeFactors) (hc : ¬ (M.factorization q+1).Prime) :
    p < j^3 ∧ ((∃ r ∈ M.primeFactors, r ∣ j ∧ ∃ b : ℕ, sigma 1 (r^M.factorization r) = p^b) ∨
      (q^4 ∣ j ∧ (residual p M q).Prime)) := by
  have hM := (Nat.mem_primeFactors.mp hq).2.2
  have h0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
  have hthin := (Nat.squarefree_iff_factorization_le_one h0).mp hG
  by_cases hn : ∀ r ∈ M.primeFactors, ¬ ∃ b : ℕ, sigma 1 (r^M.factorization r) = p^b
  · have hm := (residual_permutation hp (Nat.odd_iff.mpr (by omega)) (by omega)
      hM hpm hσ hG hn).1
    have hr := Nat.prime_of_mem_primeFactors (show residual p M q ∈ M.primeFactors from hm.mapsTo hq)
    obtain ⟨h4,hlt⟩ := composite_thin_threshold hp (by omega) ha ho hsq hpm hσ hq hc hr (hthin q)
    exact ⟨hlt,Or.inr ⟨h4,hr⟩⟩
  · push Not at hn
    obtain ⟨r,hr,b,hb⟩ := hn
    obtain ⟨hj,hlt⟩ := pure_single_threshold hp h5 ha hM ho hsq hpm hσ hr hb (hthin r)
    exact ⟨hlt,Or.inl ⟨r,hr,hj,b,hb⟩⟩

theorem all_lengths_prime {p a j M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hG : Squarefree ((sigma 1 M).gcd M))
    (hbound : j.Coprime M ∨ j^3 ≤ p) :
    ∀ q ∈ M.primeFactors, (M.factorization q+1).Prime := by
  intro q hq
  by_contra hc
  obtain ⟨hlt,h⟩ := composite_length_alternative hp h5 ha ho hsq hpm hσ hG hq hc
  have hcop := hbound.resolve_right hlt.not_ge
  have hn : ∀ r ∈ M.primeFactors, ¬ r ∣ j := fun r hr hd =>
    (Nat.prime_of_mem_primeFactors hr).ne_one
      (Nat.eq_one_of_dvd_coprimes hcop hd (Nat.dvd_of_mem_primeFactors hr))
  rcases h with ⟨r,hr,hd,_⟩ | ⟨h4,_⟩
  · exact hn r hr hd
  · exact hn q hq (dvd_trans (dvd_pow_self _ (by decide : 4 ≠ 0)) h4)

end FormalDerivativeSylvester.EulerSupplier
