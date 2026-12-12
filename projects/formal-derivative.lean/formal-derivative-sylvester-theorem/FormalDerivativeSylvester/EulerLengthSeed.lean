import FormalDerivativeSylvester.EulerPlusCrossing

/-!
# A length prime forced by one plus row

It suffices to impose the length condition on one source in the plus
half and on the primes that are one modulo the specified length.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem row_prime_mem {p a M q r : ℕ} (hp : p.Prime) (ha : Odd a) (hp2 : p ≠ 2)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ M.primeFactors) (hr : r.Prime) (hne : r ≠ p)
    (hd : r ∣ sigma 1 (q^M.factorization q)) :
    r ∣ residual p M q ∧ r ∈ M.primeFactors := by
  have hM := (Nat.mem_primeFactors.mp hq).2.2
  rw [← residual_eq p M q] at hd
  have hr' := (((Nat.coprime_primes hr hp).mpr hne).pow_right _).dvd_of_dvd_mul_left hd
  have hg := dvd_trans hr' (Finset.dvd_prod_of_mem (residual p M) hq)
  rw [residual_product hp ha hp2 hM hpm hσ] at hg
  exact ⟨hr',Nat.mem_primeFactors.mpr ⟨hr,dvd_trans hg (Nat.gcd_dvd_right _ _),hM⟩⟩

theorem length_returns {q t e : ℕ} (hq : q.Prime)
    (hq1 : t ∣ q-1) (hl : t ∣ e+1) : t ∣ sigma 1 (q^e) := by
  have h1 : (q : ZMod t) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq.one_lt.le, Nat.cast_one] at hq1
    exact sub_eq_zero.mp hq1
  rw [← ZMod.natCast_eq_zero_iff, sigma_one_apply_prime_pow hq, Nat.cast_sum]
  simpa [h1] using (ZMod.natCast_eq_zero_iff _ _).mpr hl

/-- The short block cannot consist entirely of powers of the Euler prime.
The non-Euler witness can be t itself. -/
theorem plus_length_seed {p q t j e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hplus : q ∣ p^j+1)
    (ht : t.Prime) (ht2 : t ≠ 2) (hl : t ∣ e+1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ∣ sigma 1 (q^e) ∧ (r = t ∨ t ∣ r-1) := by
  let B := sigma 1 (q^(t-1))
  have hpos := ht.one_lt
  have hev : Even (t-1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp (ht.odd_of_ne_two ht2); omega)
  have hn : B / p^B.factorization p ≠ 1 := by
    intro h
    exact pure_no_plus (b := B.factorization p) hp hp4 hq hq2 (by omega) hev hplus
      (by simpa only [h,mul_one] using (Nat.ordProj_mul_ordCompl_eq_self B p).symm)
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hn
  have h0 : B ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have hne : r ≠ p := by
    rintro rfl
    have he : r^(B.factorization r+1) ∣ B := by
      rw [pow_succ]
      exact dvd_trans (mul_dvd_mul_left _ hd) (dvd_of_eq (Nat.ordProj_mul_ordCompl_eq_self B r))
    exact (Nat.not_succ_le_self _) ((hr.pow_dvd_iff_le_factorization h0).mp he)
  have hrB : r ∣ B := dvd_trans hd (Nat.ordCompl_dvd _ _)
  unfold B at hrB
  rw [sigma_one_apply_prime_pow hq, Nat.sub_add_cancel hpos.le] at hrB
  exact ⟨r,hr,hne,dvd_trans hrB (length_block hq hl),
    (length_order hq ht hr hrB).imp_left And.left⟩

theorem length_forces_base {p a M q t j : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (ho : Odd M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) (ht : t.Prime) (ht2 : t ≠ 2) (htp : t ≠ p)
    (hq : q ∈ M.primeFactors) (hplus : q ∣ p^j+1) (hl : t ∣ M.factorization q+1)
    (hret : ∀ r ∈ M.primeFactors, t ∣ r-1 → t ∣ M.factorization r+1) :
    t ∈ M.primeFactors := by
  have hq2 : q ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨r,hr,hne,hd,hr1⟩ := plus_length_seed hp hp4 (Nat.prime_of_mem_primeFactors hq)
    hq2 hplus ht ht2 hl
  have hrm := (row_prime_mem hp ha (by omega) hpm hσ hq hr hne hd).2
  rcases hr1 with rfl | hr1
  · exact hrm
  exact (row_prime_mem hp ha (by omega) hpm hσ hrm ht htp
    (length_returns hr hr1 (hret r hrm hr1))).2

end FormalDerivativeSylvester.EulerSupplier
