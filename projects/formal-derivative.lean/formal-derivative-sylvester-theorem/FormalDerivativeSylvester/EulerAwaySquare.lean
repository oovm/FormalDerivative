import FormalDerivativeSylvester.EulerPureLocalCost

/-!
# Repetition cannot be confined to three

For a pure source with small internal valuation, the half-length must
contain its square and must pass a size test. With no pure source the
collision theorem gives an actual pair of distinct incoming rows.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- A squarefree residual after deletion of three forces a pure source
away from three. No condition on the 3-adic valuation is needed. -/
theorem third_stripped_cost {p a j M : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hp3 : p % 3 = 2) (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M)
    (hsq : IsSquare M) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hG : Squarefree (awayThree ((sigma 1 M).gcd M))) :
    ∃ q ∈ M.primeFactors, q ≠ 3 ∧ (∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b) ∧
      4 ≤ M.factorization q ∧ q^(M.factorization q - 2) ∣ j ∧ q^2 ∣ j ∧ p^3 < j^5 := by
  have hp1 := hp.one_lt
  have h5 : 5 ≤ p := by omega
  have hex : ∃ q ∈ M.primeFactors, ∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b := by
    by_contra! hn
    obtain ⟨_,_,_,_,_,u,hu,_,_,_,hd⟩ := third_collision hp h5 hp3
      (Nat.odd_iff.mpr (by omega)) hM hsq hpm hσ (fun q hq ⟨b,hb⟩ => hn q hq b hb)
    exact Nat.squarefree_iff_prime_squarefree.mp hG u (Nat.prime_of_mem_primeFactors hu)
      (by rwa [← sq])
  obtain ⟨q,hq,b,hb⟩ := hex
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq3 := pure_away_three hp hp4 hp3 hqp
    (hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hq))
    (Nat.isSquare_iff_even_factorization.mp hsq q hqp) hb
  have hthin : ((sigma 1 M).gcd M).factorization q ≤ 1 := by
    by_contra! h
    have h0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
    have hd := (hqp.pow_dvd_iff_le_factorization h0).mpr
      (show 2 ≤ ((sigma 1 M).gcd M).factorization q by omega)
    have h3 : ¬ 3 ∣ q^2 := fun hdiv => hq3
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp
        (Nat.prime_three.dvd_of_dvd_pow hdiv)).symm
    apply Nat.squarefree_iff_prime_squarefree.mp hG q hqp
    rw [← sq]
    exact Nat.dvd_ordCompl_of_dvd_not_dvd hd h3
  exact ⟨q,hq,hq3,⟨b,hb⟩,pure_thin_cost hp h5 hp3 ha hM ho hsq hpm hσ hq hb hthin⟩

/-- Either a repeated prime other than three occurs in the same G,
or the half-length has a repeated prime in common with M away from
three and satisfies the strict size test. -/
theorem third_away_square {p a j M : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hp3 : p % 3 = 2) (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M)
    (hsq : IsSquare M) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hex : Squarefree (awayThree (j.gcd M)) ∨ j^5 ≤ p^3) :
    ∃ u ∈ M.primeFactors, u ≠ 3 ∧ u^2 ∣ (sigma 1 M).gcd M := by
  have hn : ¬ Squarefree (awayThree ((sigma 1 M).gcd M)) := by
    intro hG
    obtain ⟨q,hq,hq3,_,_,_,hd,hlt⟩ := third_stripped_cost hp hp4 hp3 ha hM ho hsq hpm hσ hG
    rcases hex with hj | hj
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hm := hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hq)
      have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq q hqp)
      have hqm : q^2 ∣ M := (hqp.pow_dvd_iff_le_factorization hM).mpr (by omega)
      have h3 : ¬ 3 ∣ q^2 := fun hdiv => hq3
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp
          (Nat.prime_three.dvd_of_dvd_pow hdiv)).symm
      apply Nat.squarefree_iff_prime_squarefree.mp hj q hqp
      rw [← sq]
      exact Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_gcd hd hqm) h3
    · exact hlt.not_ge hj
  rw [Nat.squarefree_iff_prime_squarefree] at hn
  push Not at hn
  obtain ⟨u,hup,hu⟩ := hn
  have hd := dvd_trans (dvd_mul_right u u) hu
  have hg := dvd_trans hu (awayThree_dvd _)
  have hm := dvd_trans (dvd_trans hd (awayThree_dvd _)) (Nat.gcd_dvd_right _ _)
  refine ⟨u,Nat.mem_primeFactors.mpr ⟨hup,hm,hM⟩,?_,by rwa [sq]⟩
  rintro rfl
  exact awayThree_not_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hM)).ne' hd

end FormalDerivativeSylvester.EulerSupplier
