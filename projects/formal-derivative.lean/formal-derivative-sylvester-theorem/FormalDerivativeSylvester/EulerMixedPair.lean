import FormalDerivativeSylvester.EulerMixedSupply

/-!
# A squarefree common factor requires distinct mixed sources

A single source reaching the half-length forces its own square in the
common factor, whether or not other primes also supply the Euler prime.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem half_forces_square {p a j M q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hj : Odd j) (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ M.primeFactors) (hdiv : p^j ∣ sigma 1 (q^M.factorization q)) :
    q^2 ∣ (sigma 1 M).gcd M := by
  obtain ⟨hqp,hqm,hM⟩ := Nat.mem_primeFactors.mp hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hqm)
  have h := half_return_bound hp h5 hj hqp hq2 ha hdiv
    (Nat.ordProj_dvd (sigma 1 (p^a)) q)
  have h0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
  have he := (common_factor hp (Nat.odd_iff.mpr (by omega)) (by omega) hpm hσ).2
  have ht := (Nat.factorization_le_iff_dvd hM
    (mul_ne_zero (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0)).mpr
    (show M ∣ sigma 1 (p^a) * (sigma 1 M).gcd M by rw [he]; exact dvd_mul_left _ _) q
  rw [Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0,
    Finsupp.add_apply] at ht
  have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq q hqp)
  have hpos := hqp.factorization_pos_of_dvd hM hqm
  rw [hqp.pow_dvd_iff_le_factorization h0]
  omega

/-- The half-length is attained by the mixed block but never by a
singleton in that block. In particular this excludes j = 1 once the
total p-valuation is used. -/
theorem two_mixed {p a j M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hj : Odd j) (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hG : Squarefree ((sigma 1 M).gcd M)) :
    ∃ q ∈ mixed p M, ∃ r ∈ mixed p M, q ≠ r := by
  classical
  have h := mixed_half hp h5 ha hM ho hsq hpm hσ hG
  have hsub : mixed p M ⊆ M.primeFactors := (Finset.filter_subset _ _).trans
    (show suppliers p M ⊆ M.primeFactors from Finset.filter_subset _ _)
  obtain ⟨q,hq⟩ : (mixed p M).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, show block M ∅ = 1 by simp [block],
      sigma_one] at h
    exact (one_lt_pow₀ hp.one_lt (by omega : j ≠ 0)).ne (Nat.eq_one_of_dvd_one h).symm
  refine ⟨q,hq,?_⟩
  by_contra! hn
  have he : mixed p M = {q} := by
    ext r
    rw [Finset.mem_singleton]
    exact ⟨fun hr => (hn r hr).symm, fun h => h.symm ▸ hq⟩
  rw [he, show block M {q} = q^M.factorization q by simp [block]] at h
  have hd := half_forces_square hp h5 hj ha ho hsq hpm hσ (hsub hq) h
  have hqp := Nat.prime_of_mem_primeFactors (hsub hq)
  have h0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
  rw [hqp.pow_dvd_iff_le_factorization h0] at hd
  have hu := (Nat.squarefree_iff_factorization_le_one h0).mp hG q
  omega

end FormalDerivativeSylvester.EulerSupplier
