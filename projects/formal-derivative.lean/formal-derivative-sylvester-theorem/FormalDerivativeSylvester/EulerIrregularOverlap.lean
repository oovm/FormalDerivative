import FormalDerivativeSylvester.EulerSeparatePowers

/-!
# A shared prime or a distinct pure source

There is no squarefreeness assumption here. Repeated factors within
one row cannot by themselves explain a length outside the two shapes.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem irregular_overlap_or_pure {p a M q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hq : q ∈ M.primeFactors)
    (hc : ¬ (M.factorization q+1).Prime) (hns : ¬ ∃ t : ℕ, t.Prime ∧ M.factorization q+1 = t^2) :
    (∃ r ∈ M.primeFactors, r ≠ q ∧ (M.factorization r+1).Prime ∧
      ∃ b : ℕ, sigma 1 (r^M.factorization r) = p^b) ∨
    (∃ r ∈ M.primeFactors, ∃ s ∈ M.primeFactors, r ≠ s ∧
      ∃ u ∈ M.primeFactors, u ∣ residual p M r ∧ u ∣ residual p M s ∧
        u^2 ∣ (sigma 1 M).gcd M) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hM := (Nat.mem_primeFactors.mp hq).2.2
  have hne : ∀ r ∈ M.primeFactors, residual p M r ≠ 1 := by
    intro r hr he
    have hb := (residual_eq p M r).symm
    rw [he,mul_one] at hb
    have hlen := pure_source_prime_length hp hp2 hsq hr hb
    exact hn ⟨r,hr,fun h => hc (h ▸ hlen),hlen,_,hb⟩
  have heq := residual_product hp ha hp2 hM hpm hσ
  have hd : (∏ r ∈ M.primeFactors, residual p M r) ∣ M := by
    rw [heq]; exact Nat.gcd_dvd_right _ _
  by_contra hn'
  have hsep : ∀ r ∈ M.primeFactors, ∀ s ∈ M.primeFactors, ∀ u ∈ M.primeFactors,
      u ∣ residual p M r → u ∣ residual p M s → r = s := by
    intro r hr s hs u hu hur hus
    by_contra hrs
    apply hn'
    refine ⟨r,hr,s,hs,hrs,u,hu,hur,hus,?_⟩
    rw [sq,← heq,← Finset.prod_erase_mul _ (residual p M) hr]
    exact mul_dvd_mul (dvd_trans hus (Finset.dvd_prod_of_mem (residual p M)
      (Finset.mem_erase.mpr ⟨Ne.symm hrs,hs⟩))) hur
  obtain ⟨hperm,hpow⟩ := separate_power_cover hM hd hne hsep
  have hu : (residual p M q).minFac ∈ M.primeFactors := hperm.mapsTo hq
  exact hns ((power_target_shape hp hp2 ho hsq hq hu (hpow q hq)).resolve_left hc)

/-- The thinness test is only at pure sources, so every other row may
already contain a repeated prime. -/
theorem irregular_shared_target {p a j M q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (hq : q ∈ M.primeFactors)
    (hc : ¬ (M.factorization q+1).Prime) (hns : ¬ ∃ t : ℕ, t.Prime ∧ M.factorization q+1 = t^2)
    (hbound : j.Coprime M ∨ j^3 ≤ p)
    (hthin : ∀ r ∈ M.primeFactors, (∃ b : ℕ, sigma 1 (r^M.factorization r) = p^b) →
      ((sigma 1 M).gcd M).factorization r ≤ 1) :
    ∃ r ∈ M.primeFactors, ∃ s ∈ M.primeFactors, r ≠ s ∧
      ∃ u ∈ M.primeFactors, u ∣ residual p M r ∧ u ∣ residual p M s ∧
        u^2 ∣ (sigma 1 M).gcd M := by
  apply (irregular_overlap_or_pure hp (by omega) (Nat.odd_iff.mpr (by omega))
    ho hsq hpm hσ hq hc hns).resolve_left
  rintro ⟨r,hr,_,_,b,hb⟩
  have hM := (Nat.mem_primeFactors.mp hq).2.2
  obtain ⟨hd,hlt⟩ := pure_single_threshold hp h5 ha hM ho hsq hpm hσ hr hb
    (hthin r hr ⟨b,hb⟩)
  exact (Nat.prime_of_mem_primeFactors hr).ne_one (Nat.eq_one_of_dvd_coprimes
    (hbound.resolve_right hlt.not_ge) hd (Nat.dvd_of_mem_primeFactors hr))

end FormalDerivativeSylvester.EulerSupplier
