import FormalDerivativeSylvester.EulerStripThree

/-!
# A collision at a prime other than three

Each non-pure source has a residual factor away from three. If no
source is pure, the least such primes give a self-map of the support
missing three. Noninjectivity detects two distinct sources, even when
the residuals are not squarefree.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem third_mem {p a M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hp3 : p % 3 = 2)
    (ha : Odd a) (hM : M ≠ 0) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) : 3 ∈ M.primeFactors := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨H,_,hd,_,_,hm⟩ := euler_balance hp (show a+1=2*(v+1) by omega)
    (show 2*(k+1)=p+1 by omega) hpm hσ
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    dvd_trans (by omega : 3 ∣ k+1) (dvd_trans hd hm),hM⟩

/-- A missing target forces a common prime in two *different* rows. -/
theorem missing_collision {M t : ℕ} {R : ℕ → ℕ} (hM : M ≠ 0)
    (ht : t ∈ M.primeFactors) (hd : (∏ q ∈ M.primeFactors, R q) ∣ M)
    (hmiss : ¬ t ∣ ∏ q ∈ M.primeFactors, R q)
    (hne : ∀ q ∈ M.primeFactors, R q ≠ 1) :
    ∃ q ∈ M.primeFactors, ∃ r ∈ M.primeFactors, q ≠ r ∧
      ∃ u ∈ M.primeFactors, u ≠ t ∧ u ∣ R q ∧ u ∣ R r ∧
        u^2 ∣ ∏ i ∈ M.primeFactors, R i := by
  let f := fun q => (R q).minFac
  have hfd : ∀ q ∈ M.primeFactors, f q ∣ ∏ i ∈ M.primeFactors, R i :=
    fun q hq => dvd_trans (Nat.minFac_dvd _) (Finset.dvd_prod_of_mem R hq)
  have hmap : Set.MapsTo f (↑M.primeFactors) (↑M.primeFactors) :=
    fun q hq => Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (hne q hq),dvd_trans (hfd q hq) hd,hM⟩
  have hn : ¬ Set.InjOn f (↑M.primeFactors) := by
    intro hi
    obtain ⟨q,hq,he⟩ := Finset.surjOn_of_injOn_of_card_le f hmap hi le_rfl ht
    exact hmiss (he ▸ hfd q hq)
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨q,hq,r,hr,he,hqr⟩ := hn
  have hu : f q ∣ R r := by rw [he]; exact Nat.minFac_dvd _
  refine ⟨q,hq,r,hr,hqr,f q,hmap hq,fun h => hmiss (h ▸ hfd q hq),Nat.minFac_dvd _,hu,?_⟩
  rw [sq, ← Finset.prod_erase_mul _ R hq]
  exact mul_dvd_mul (dvd_trans hu (Finset.dvd_prod_of_mem R
    (Finset.mem_erase.mpr ⟨Ne.symm hqr,hr⟩))) (Nat.minFac_dvd _)

/-- The repeated target lies in M and is neither p nor three. The
witnesses do not depend on any upper bound on the multiplicity of three. -/
theorem third_collision {p a M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (ha : Odd a) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hn : ∀ q ∈ M.primeFactors, ¬ ∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b) :
    ∃ q ∈ M.primeFactors, ∃ r ∈ M.primeFactors, q ≠ r ∧
      ∃ u ∈ M.primeFactors, u ≠ 3 ∧ u ∣ sigma 1 (q^M.factorization q) ∧
        u ∣ sigma 1 (r^M.factorization r) ∧ u^2 ∣ awayThree ((sigma 1 M).gcd M) := by
  let R := fun q => awayThree (residual p M q)
  have he : (∏ i ∈ M.primeFactors, R i) = awayThree ((sigma 1 M).gcd M) := by
    unfold R
    rw [← awayThree_prod, residual_product hp ha (by omega) hM hpm hσ]
  have hd : (∏ i ∈ M.primeFactors, R i) ∣ M := by
    rw [he]; exact dvd_trans (awayThree_dvd _) (Nat.gcd_dvd_right _ _)
  have hm : ¬ 3 ∣ ∏ i ∈ M.primeFactors, R i := by
    rw [he]; exact awayThree_not_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hM)).ne'
  have hu : ∀ q ∈ M.primeFactors, R q ≠ 1 := by
    intro q hq h
    have hqp := Nat.prime_of_mem_primeFactors hq
    exact hn q hq (stripped_pure hp hp3 hqp (Nat.isSquare_iff_even_factorization.mp hsq q hqp) h)
  obtain ⟨q,hq,r,hr,hqr,u,hup,hu3,huq,hur,hs⟩ :=
    missing_collision hM (third_mem hp h5 hp3 ha hM hpm hσ) hd hm hu
  have hv : ∀ i, R i ∣ sigma 1 (i^M.factorization i) := fun i =>
    dvd_trans (awayThree_dvd _) (Nat.ordCompl_dvd _ _)
  exact ⟨q,hq,r,hr,hqr,u,hup,hu3,dvd_trans huq (hv q),dvd_trans hur (hv r),by rwa [← he]⟩

end FormalDerivativeSylvester.EulerSupplier
