import FormalDerivativeSylvester.EulerMixedPair

/-!
# A permutation on the support of the square part

Removing the full p-part from each local sum leaves a product equal to G.
If G is squarefree and no residual is one, the remaining factors themselves
give a fixed-point-free permutation, not just a choice of outgoing primes.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

noncomputable def residual (p M q : ℕ) : ℕ :=
  let s := sigma 1 (q ^ M.factorization q)
  s / p ^ s.factorization p

theorem residual_eq (p M q : ℕ) :
    p ^ (sigma 1 (q ^ M.factorization q)).factorization p * residual p M q =
      sigma 1 (q ^ M.factorization q) :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

theorem residual_product {p a M : ℕ} (hp : p.Prime) (ha : Odd a) (hp2 : p ≠ 2)
    (hM : M ≠ 0) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    (∏ q ∈ M.primeFactors, residual p M q) = (sigma 1 M).gcd M := by
  let f := fun q : ℕ => sigma 1 (q ^ M.factorization q)
  have h : ∀ S : Finset ℕ, (∏ q ∈ S, residual p M q) =
      (∏ q ∈ S, f q) / p ^ (∏ q ∈ S, f q).factorization p := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S hq ih =>
      rw [Finset.prod_insert hq, Finset.prod_insert hq, ih, Nat.ordCompl_mul]
      rfl
  have hprod : (∏ q ∈ M.primeFactors, f q) = sigma 1 M :=
    (isMultiplicative_sigma.multiplicative_factorization _ hM).symm
  have hno : ¬ p ∣ (sigma 1 M).gcd M := fun h =>
    hp.coprime_iff_not_dvd.mp hpm (dvd_trans h (Nat.gcd_dvd_right _ _))
  rw [h, hprod]
  exact (congrArg (fun n : ℕ => n / p ^ n.factorization p)
    (common_factor hp ha hp2 hpm hσ).1).trans (Nat.ordCompl_pow_mul_of_not_dvd a hp hno)

private theorem separate {M : ℕ} {R : ℕ → ℕ}
    (hs : Squarefree (∏ q ∈ M.primeFactors, R q))
    {q r t : ℕ} (hq : q ∈ M.primeFactors) (hr : r ∈ M.primeFactors)
    (ht : t.Prime) (hd : t ∣ R q) (hd' : t ∣ R r) : q = r := by
  by_contra hn
  apply (Nat.squarefree_iff_prime_squarefree.mp hs t ht)
  rw [← Finset.prod_erase_mul _ R hq]
  exact mul_dvd_mul (dvd_trans hd' (Finset.dvd_prod_of_mem R
    (Finset.mem_erase.mpr ⟨Ne.symm hn,hr⟩))) hd

/-- The cardinality argument applies to any squarefree allocation supported
on M. Surjectivity first holds for the least prime divisors; it forces
each residual to have no additional factor. -/
theorem support_permutation {M : ℕ} {R : ℕ → ℕ} (hM : M ≠ 0)
    (hs : Squarefree (∏ q ∈ M.primeFactors, R q))
    (hd : (∏ q ∈ M.primeFactors, R q) ∣ M)
    (hne : ∀ q ∈ M.primeFactors, R q ≠ 1) :
    Set.BijOn R (↑M.primeFactors) (↑M.primeFactors) := by
  let f := fun q => (R q).minFac
  have hf : ∀ q ∈ M.primeFactors, (f q).Prime := fun q hq => Nat.minFac_prime (hne q hq)
  have mem : ∀ q ∈ M.primeFactors, ∀ t : ℕ, t.Prime → t ∣ R q → t ∈ M.primeFactors :=
    fun q hq t ht h => Nat.mem_primeFactors.mpr
      ⟨ht,dvd_trans h (dvd_trans (Finset.dvd_prod_of_mem R hq) hd),hM⟩
  have hmap : Set.MapsTo f (↑M.primeFactors) (↑M.primeFactors) :=
    fun q hq => mem q hq _ (hf q hq) (Nat.minFac_dvd _)
  have hi : Set.InjOn f (↑M.primeFactors) := by
    intro q hq r hr he
    exact separate hs hq hr (hf q hq) (Nat.minFac_dvd _) (by rw [he]; exact Nat.minFac_dvd _)
  have hu := Finset.surjOn_of_injOn_of_card_le f hmap hi le_rfl
  have heq : ∀ q ∈ M.primeFactors, R q = f q := by
    intro q hq
    obtain ⟨k,hk⟩ := (show f q ∣ R q from Nat.minFac_dvd _)
    by_cases hk1 : k = 1
    · rw [hk,hk1,mul_one]
    have hkp := Nat.minFac_prime hk1
    have hkd : k.minFac ∣ R q := by rw [hk]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
    obtain ⟨r,hr,he⟩ := hu (mem q hq _ hkp hkd)
    have he' : q = r := separate hs hq hr hkp hkd (by rw [← he]; exact Nat.minFac_dvd _)
    subst r
    exfalso
    apply (Nat.squarefree_iff_prime_squarefree.mp hs _ hkp)
    apply dvd_trans _ (Finset.dvd_prod_of_mem R hq)
    rw [hk,he]
    exact mul_dvd_mul (dvd_refl _) (Nat.minFac_dvd _)
  refine ⟨fun q hq => by rw [heq q hq]; exact hmap hq, ?_, ?_⟩
  · intro q hq r hr he
    exact hi hq hr (by rw [← heq q hq, ← heq r hr]; exact he)
  · intro t ht
    obtain ⟨q,hq,h⟩ := hu ht
    exact ⟨q,hq,(heq q hq).trans h⟩

theorem residual_permutation {p a M : ℕ} (hp : p.Prime) (ha : Odd a) (hp2 : p ≠ 2)
    (hM : M ≠ 0) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hG : Squarefree ((sigma 1 M).gcd M))
    (hn : ∀ q ∈ M.primeFactors, ¬ ∃ b : ℕ, sigma 1 (q ^ M.factorization q) = p^b) :
    Set.BijOn (residual p M) (↑M.primeFactors) (↑M.primeFactors) ∧
    (∀ q ∈ M.primeFactors, residual p M q ≠ q) ∧
    (sigma 1 M).gcd M = ∏ q ∈ M.primeFactors, q := by
  have he := residual_product hp ha hp2 hM hpm hσ
  have hb := support_permutation (R := residual p M) hM (by rwa [he])
    (by rw [he]; exact Nat.gcd_dvd_right _ _) (by
      intro q hq hr
      apply hn q hq
      exact ⟨_,by rw [← residual_eq p M q,hr,mul_one]⟩)
  refine ⟨hb,?_,?_⟩
  · intro q hq heq
    have hqp := Nat.prime_of_mem_primeFactors hq
    apply hqp.coprime_iff_not_dvd.mp (sigma_coprime (e := M.factorization q) hqp)
    rw [← residual_eq p M q,heq]
    exact dvd_mul_left _ _
  · rw [← he]
    exact Finset.prod_nbij (residual p M) (fun _ hq => hb.mapsTo hq)
      hb.injOn hb.surjOn (fun _ _ => rfl)

end FormalDerivativeSylvester.EulerSupplier
