import FormalDerivativeSylvester.EulerPureOrder

/-!
# Simultaneous bound for pure contributions

The remaining factor G = gcd(σ(M),M) accounts for the entire non-Euler
input to M. When G = d w² with d squarefree, different pure suppliers
must charge different prime coordinates of the same j³ w⁵.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- Removing the Euler power leaves exactly the common divisor. -/
theorem common_factor {p a M : ℕ} (hp : p.Prime) (ha : Odd a) (hp2 : p ≠ 2)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    sigma 1 M = p^a * (sigma 1 M).gcd M ∧
    sigma 1 (p^a) * (sigma 1 M).gcd M = 2*M := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hpm.pow_left a)] at hσ
  have hd : p^a ∣ sigma 1 M := by
    apply ((sigma_coprime (e := a) hp).pow_left a).dvd_of_dvd_mul_left
    rw [hσ]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨G,hG⟩ := hd
  have hx : sigma 1 (p^a) * G = 2*M := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a)
    rw [mul_left_comm, ← hG, hσ, mul_left_comm]
  have hv : 2 ∣ sigma 1 (p^a) := by
    obtain ⟨v,hv⟩ := ha
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
    obtain ⟨H,hH,_⟩ := euler_balance hp (show a+1=2*(v+1) by omega)
      (show 2*(k+1)=p+1 by omega) hpm (by rwa [isMultiplicative_sigma.map_mul_of_coprime
      (hpm.pow_left a)])
    exact ⟨H,hH.symm⟩
  obtain ⟨H,hH⟩ := hv
  have hgm : G ∣ M := by
    rw [hH, mul_assoc] at hx
    rw [← Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hx]
    exact dvd_mul_left _ _
  have hgcd : (sigma 1 M).gcd M = G := by
    rw [hG, (hpm.pow_left a).gcd_mul_left_cancel, Nat.gcd_eq_left hgm]
  rw [hgcd]
  exact ⟨hG,hx⟩

/-- A pure geometric sum must fit on its own coordinate. -/
theorem pure_coordinate {p q a j e b t u : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : q.Prime) (hq2 : q ≠ 2) (ha : a+1 = 2*j) (he : 0 < e) (hev : Even e)
    (hpow : sigma 1 (q^e) = p^b)
    (hs : e ≤ (sigma 1 (p^a)).factorization q + t) (ht : t ≤ 1 + 2*u) :
    e+1 ≤ 3*j.factorization q + 5*u := by
  have hc := pure_return_order hp hq hq2 ha he hpow
  rw [Nat.even_iff] at hev
  by_cases h : e = 2
  · subst e
    have := pure_square_order hp h5 hq hq2 ha hpow
    omega
  · omega

/-- The set S is arbitrary; the bound applies simultaneously to all
pure factors, with no restriction on the other local divisor sums. -/
theorem pure_product {p a j M d w : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (ha : a+1 = 2*j) (hM : M ≠ 0)
    (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hG : (sigma 1 M).gcd M = d*w^2) (hd : Squarefree d)
    (hS : S ⊆ M.primeFactors) (hpure : ∀ q ∈ S, ∃ b : ℕ, sigma 1 (q^M.factorization q) = p^b) :
    sigma 1 (block M S) ≤ j^3*w^5 := by
  have h0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
  rw [hG] at h0
  have hd0 := left_ne_zero_of_mul h0
  have hw0 := right_ne_zero_of_mul h0
  have hw : w ≠ 0 := by intro h; simp [h] at hw0
  have hj : j ≠ 0 := by omega
  have he := (common_factor hp (Nat.odd_iff.mpr (by omega)) (by omega) hpm hσ).2
  rw [hG] at he
  have hle := (Nat.factorization_le_iff_dvd hM
    (mul_ne_zero (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0)).mpr
    (show M ∣ sigma 1 (p^a) * (d*w^2) by rw [he]; exact dvd_mul_left _ _)
  let f := fun q : ℕ => M.factorization q + 1
  rw [block_sigma hS]
  apply le_trans (b := ∏ q ∈ S, q ^ f q)
  · refine Finset.prod_le_prod (fun q hq => ?_)
    have hqp := Nat.prime_of_mem_primeFactors (hS hq)
    have hg := geom_sum_mul_add (q-1) (M.factorization q+1)
    rw [Nat.sub_add_cancel hqp.one_lt.le, ← sigma_one_apply_prime_pow hqp] at hg
    have hl := Nat.le_mul_of_pos_right (sigma 1 (q^M.factorization q))
      (show 0 < q-1 from Nat.sub_pos_of_lt hqp.one_lt)
    unfold f
    omega
  · apply Nat.le_of_dvd (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hj) 3)
      (pow_pos (Nat.pos_of_ne_zero hw) 5))
    apply prime_powers_dvd (fun q hq => Nat.prime_of_mem_primeFactors (hS hq))
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors (hS hq)
    have hq2 : q ≠ 2 := by
      intro h
      subst q
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors (hS hq)))
    have ht := hle q
    rw [Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0,
      Finsupp.add_apply, Nat.factorization_mul hd0 hw0, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at ht
    obtain ⟨b,hb⟩ := hpure q hq
    rw [hqp.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero 3 hj) (pow_ne_zero 5 hw)),
      Nat.factorization_mul (pow_ne_zero 3 hj) (pow_ne_zero 5 hw), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact pure_coordinate hp h5 hqp hq2 ha
      (hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors (hS hq)))
      (Nat.isSquare_iff_even_factorization.mp hsq q hqp) hb ht
      (Nat.add_le_add_right ((Nat.squarefree_iff_factorization_le_one hd0).mp hd q) _)

end FormalDerivativeSylvester.EulerSupplier
