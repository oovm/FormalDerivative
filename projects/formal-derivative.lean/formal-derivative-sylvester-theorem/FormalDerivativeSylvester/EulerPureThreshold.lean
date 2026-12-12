import FormalDerivativeSylvester.EulerMaxCollision

/-!
# A pure source with at most one internal copy

The bound uses one coordinate of G and therefore permits arbitrary
repetition everywhere else. No assumption modulo three is needed.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem pure_single_threshold {p a j M q b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ M.primeFactors) (hb : sigma 1 (q^M.factorization q) = p^b)
    (hthin : ((sigma 1 M).gcd M).factorization q ≤ 1) :
    q ∣ j ∧ p < j^3 := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  have hpos := hqp.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hq)
  have h0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
  have hmul := (common_factor hp (Nat.odd_iff.mpr (by omega)) (by omega) hpm hσ).2
  have hl := (Nat.factorization_le_iff_dvd hM
    (mul_ne_zero (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0)).mpr
    (show M ∣ sigma 1 (p^a) * (sigma 1 M).gcd M by rw [hmul]; exact dvd_mul_left _ _) q
  rw [Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0,
    Finsupp.add_apply] at hl
  have hc := pure_coordinate (u := 0) hp h5 hqp hq2 ha hpos
    (Nat.isSquare_iff_even_factorization.mp hsq q hqp) hb hl (by omega)
  have hj : j ≠ 0 := by omega
  have hb0 : b ≠ 0 := by
    intro hz
    have ht := sigma_gt (one_lt_pow₀ hqp.one_lt hpos.ne')
    rw [hb,hz,pow_zero] at ht
    exact (Nat.one_le_pow _ _ hqp.pos).not_gt ht
  refine ⟨(hqp.dvd_iff_one_le_factorization hj).mpr (by omega),?_⟩
  have hg := geom_sum_mul_add (q-1) (M.factorization q+1)
  rw [Nat.sub_add_cancel hqp.one_lt.le, ← sigma_one_apply_prime_pow hqp, hb] at hg
  calc
    p ≤ p^b := Nat.le_self_pow hb0 _
    _ < q^(M.factorization q+1) := by
      have := Nat.le_mul_of_pos_right (p^b) (Nat.sub_pos_of_lt hqp.one_lt)
      omega
    _ ≤ (q^j.factorization q)^3 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hqp.pos (by omega)
    _ ≤ j^3 := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hj)
      (Nat.ordProj_dvd j q)) _

/-- A pure row cannot start at a prime whose square divides p+1.
Indeed p^(2b)-1 has order one at q, since p^b-1 does and q is odd. -/
theorem pure_no_plus_square {p q e b : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (he : 0 < e) (hb : sigma 1 (q^e) = p^b) : ¬ q^2 ∣ p+1 := by
  intro hd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hs : p^b = q * sigma 1 (q^k) + 1 := by
    rw [← hb, sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
      Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    simp only [pow_succ']
  have h2 : q^2 ∣ p^2-1 := by
    rw [show p^2-1 = (p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_of_dvd_left hd _
  have hpow := dvd_trans h2 (Nat.sub_dvd_pow_sub_pow (p^2) 1 b)
  rw [one_pow, ← pow_mul, mul_comm 2 b, pow_mul, hs,
    show (q*sigma 1 (q^k)+1)^2-1 =
      q * (sigma 1 (q^k) * (q*sigma 1 (q^k)+2)) by
        apply Nat.sub_eq_of_eq_add
        ring, sq q] at hpow
  have hqdiv := Nat.dvd_of_mul_dvd_mul_left hq.pos hpow
  have hn := hq.coprime_iff_not_dvd.mp (sigma_coprime (e := k) hq)
  have hu := (hq.dvd_mul.mp hqdiv).resolve_left hn
  have hqt := (Nat.dvd_add_right (dvd_mul_right q _)).mp hu
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqt)

end FormalDerivativeSylvester.EulerSupplier
