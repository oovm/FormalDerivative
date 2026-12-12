import FormalDerivativeSylvester.EulerMissingMax

/-!
# Shared largest residual factors

All excluded maxima are removed at once. The two witnesses have the
same *largest* prime after removal of the Euler power, even when the
two residuals contain many smaller, repeated primes.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

def IsRowMax (p M q u : ℕ) : Prop :=
  u ∈ (residual p M q).primeFactors ∧ ∀ v ∈ (residual p M q).primeFactors, v ≤ u

theorem row_max_exists {p M q : ℕ} (hq : q.Prime)
    (hn : ¬ ∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b) :
    ∃ u : ℕ, IsRowMax p M q u := by
  have h0 := (sigma_pos 1 _ (pow_ne_zero (M.factorization q) hq.ne_zero)).ne'
  rw [← residual_eq p M q] at h0
  have h1 : residual p M q ≠ 1 := fun he =>
    hn ⟨_,by rw [← residual_eq p M q,he,mul_one]⟩
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h1
  have hs : (residual p M q).primeFactors.Nonempty :=
    ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hd,right_ne_zero_of_mul h0⟩⟩
  exact ⟨_,Finset.max'_mem _ hs,fun v hv => Finset.le_max' _ v hv⟩

theorem max_collision {p a M t : ℕ} (hp : p.Prime) (ha : Odd a) (hp2 : p ≠ 2)
    (hM : M ≠ 0) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (ht : t ∈ M.primeFactors) (hex : ExcludedMax p t)
    (hn : ∀ q ∈ M.primeFactors, ¬ ∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b) :
    ∃ q ∈ M.primeFactors, ∃ r ∈ M.primeFactors, q ≠ r ∧
      ∃ u ∈ M.primeFactors, ¬ ExcludedMax p u ∧ IsRowMax p M q u ∧
        IsRowMax p M r u ∧ u^2 ∣ (sigma 1 M).gcd M := by
  classical
  have he := residual_product hp ha hp2 hM hpm hσ
  have hall : ∀ q : ℕ, ∃ u, q ∈ M.primeFactors → IsRowMax p M q u := by
    intro q
    by_cases hq : q ∈ M.primeFactors
    · obtain ⟨u,hu⟩ := row_max_exists (Nat.prime_of_mem_primeFactors hq) (hn q hq)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨1,fun h => (hq h).elim⟩
  choose f hf using hall
  have hmap : Set.MapsTo f (↑M.primeFactors) (↑M.primeFactors) := by
    intro q hq
    have h := (hf q hq).1
    have hd := dvd_trans (Nat.dvd_of_mem_primeFactors h) (Finset.dvd_prod_of_mem (residual p M) hq)
    rw [he] at hd
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
      dvd_trans hd (Nat.gcd_dvd_right _ _),hM⟩
  have hok : ∀ q ∈ M.primeFactors, ¬ ExcludedMax p (f q) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    exact residual_max_allowed hp hqp (Nat.isSquare_iff_even_factorization.mp hsq q hqp)
      (hf q hq).1 (hf q hq).2
  have hni : ¬ Set.InjOn f (↑M.primeFactors) := by
    intro hi
    obtain ⟨q,hq,h⟩ := Finset.surjOn_of_injOn_of_card_le f hmap hi le_rfl ht
    exact hok q hq (by rwa [h])
  unfold Set.InjOn at hni
  push Not at hni
  obtain ⟨q,hq,r,hr,heq,hqr⟩ := hni
  have hr' : IsRowMax p M r (f q) := by rw [heq]; exact hf r hr
  refine ⟨q,hq,r,hr,hqr,f q,hmap hq,hok q hq,hf q hq,hr',?_⟩
  rw [sq, ← he, ← Finset.prod_erase_mul _ (residual p M) hq]
  exact mul_dvd_mul (dvd_trans (Nat.dvd_of_mem_primeFactors hr'.1)
    (Finset.dvd_prod_of_mem (residual p M) (Finset.mem_erase.mpr ⟨Ne.symm hqr,hr⟩)))
    (Nat.dvd_of_mem_primeFactors (hf q hq).1)

end FormalDerivativeSylvester.EulerSupplier
