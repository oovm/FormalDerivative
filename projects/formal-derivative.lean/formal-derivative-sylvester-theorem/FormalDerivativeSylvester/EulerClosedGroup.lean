import FormalDerivativeSylvester.EulerPlusExit

/-!
# A closed group pays for its entire part of the Euler sum

Keep the original prime powers of M. If no residual from the group
reaches its complement, the Euler input and every internal residual
divide the group together, with all multiplicities retained.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

noncomputable def supplyAt (p M q : ℕ) : ℕ :=
  (sigma 1 (q ^ M.factorization q)).factorization p

theorem supply_product {M : ℕ} {T : Finset ℕ} (p : ℕ) (ht : T ⊆ M.primeFactors) :
    sigma 1 (block M T) =
      p^(∑ q ∈ T, supplyAt p M q) * ∏ q ∈ T, residual p M q := by
  rw [block_sigma ht, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun q _ => (residual_eq p M q).symm)

theorem total_supply {p a M : ℕ} (hp : p.Prime) (ha : Odd a) (hp2 : p ≠ 2)
    (hM : M ≠ 0) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    ∑ q ∈ M.primeFactors, supplyAt p M q = a := by
  have h := supply_product (M := M) p (Finset.Subset.refl M.primeFactors)
  rw [residual_product hp ha hp2 hM hpm hσ, show block M M.primeFactors = M from
    (Nat.prod_primeFactors_pow_factorization hM).symm] at h
  exact Nat.pow_right_injective hp.two_le
    (Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM))
      (h.symm.trans (common_factor hp ha hp2 hpm hσ).1))

/-- C need only divide the Euler input supported on T. The remaining
rows may send additional factors into T. -/
theorem closed_group_cost {p M C : ℕ} {T : Finset ℕ} (hM : M ≠ 0)
    (ht : T ⊆ M.primeFactors) (hc : 1 < C)
    (hd : C * (∏ q ∈ M.primeFactors, residual p M q) ∣ M)
    (hs : ∀ u ∈ M.primeFactors, u ∣ C → u ∈ T)
    (hclosed : ∀ q ∈ T, ∀ u ∈ M.primeFactors, u ∣ residual p M q → u ∈ T) :
    C < p^(∑ q ∈ T, supplyAt p M q) := by
  let R := ∏ q ∈ T, residual p M q
  have htfull : block M T * block M (M.primeFactors \ T) = M := by
    unfold block
    rw [mul_comm, Finset.prod_sdiff ht, ← Nat.prod_primeFactors_pow_factorization hM]
  have hd' : C * R ∣ M := dvd_trans
    (mul_dvd_mul_left C (Finset.prod_dvd_prod_of_subset T M.primeFactors _ ht)) hd
  have hcop : (C * R).Coprime (block M (M.primeFactors \ T)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro u hu
    obtain ⟨hum,hut⟩ := Finset.mem_sdiff.mp hu
    have hup := Nat.prime_of_mem_primeFactors hum
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hup.coprime_iff_not_dvd.mpr
    intro hu'
    rcases hup.dvd_mul.mp hu' with h | h
    · exact hut (hs u hum h)
    · obtain ⟨q,hq,hqu⟩ := (hup.prime.dvd_finsetProd_iff _).mp h
      exact hut (hclosed q hq u hum hqu)
  have hdiv : C * R ∣ block M T := hcop.dvd_of_dvd_mul_right (by rwa [htfull])
  have h0 : block M T ≠ 0 := left_ne_zero_of_mul (htfull.symm ▸ hM : _ * _ ≠ 0)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdiv
  have hgt := sigma_gt (hc.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
    (dvd_trans (dvd_mul_right C R) hdiv)))
  rw [supply_product p ht] at hgt
  exact Nat.lt_of_mul_lt_mul_right (hle.trans_lt hgt)

end FormalDerivativeSylvester.EulerSupplier
