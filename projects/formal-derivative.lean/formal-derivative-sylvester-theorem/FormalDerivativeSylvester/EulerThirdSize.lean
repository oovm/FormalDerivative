import FormalDerivativeSylvester.EulerThirdObstruction

/-!
# A size obstruction independent of the support

The pure source forced by three has exponent at least four. At exponent
b = 1 in the local sum, the extra factor of q in p-1 must be charged
against j. For b ≥ 2 use the full power on the other side instead.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem pure_large_size {p q e b j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : 4 ≤ e) (hs : sigma 1 (q^e) = p^b)
    (hd : q^(e-2) ∣ j) (hj : j ≠ 0) (hl : b = 1 → q^(e-1) ∣ j) :
    p^3 < j^5 := by
  have hg := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_lt.le, ← sigma_one_apply_prime_pow hq, hs] at hg
  have ht : p^b < q^(e+1) := by
    have := Nat.le_mul_of_pos_right (p^b) (Nat.sub_pos_of_lt hq.one_lt)
    omega
  have hb : b ≠ 0 := by
    intro h
    have hh := sigma_gt (one_lt_pow₀ hq.one_lt (by omega : e ≠ 0))
    rw [hs,h,pow_zero] at hh
    exact (Nat.one_le_pow e q hq.pos).not_gt hh
  by_cases hb1 : b = 1
  · rw [hb1, pow_one] at ht
    calc
      p^3 < (q^(e+1))^3 := Nat.pow_lt_pow_left ht (by decide)
      _ ≤ (q^(e-1))^5 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right hq.pos (by omega)
      _ ≤ j^5 := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) (hl hb1)) _
  · have h2 := lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ b)) ht
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    calc
      (p^3)^2 = (p^2)^3 := by ring
      _ < (q^(e+1))^3 := Nat.pow_lt_pow_left h2 (by decide)
      _ ≤ (q^(e-2))^10 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right hq.pos (by omega)
      _ ≤ j^10 := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hd) _
      _ = (j^5)^2 := by ring

theorem third_size {p a j M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (ha : a+1 = 2*j) (hM : M ≠ 0) (ho : Odd M)
    (hsq : IsSquare M) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hG : Squarefree ((sigma 1 M).gcd M)) : p^3 < j^5 := by
  obtain ⟨q,hq,b,hb,h4,hd,_⟩ := third_square_cost hp h5 hp3 ha hM ho hsq hpm hσ hG
  have hqp := Nat.prime_of_mem_primeFactors hq
  apply pure_large_size hp hqp h4 hb hd (by omega)
  intro h1
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  have hpos : 0 < M.factorization q := by omega
  have hcost := pure_return_order hp hqp hq2 ha hpos hb
  rw [h1,pow_one] at hb
  have hqp1 : q ∣ p-1 := by
    rw [← hb, sigma_one_apply_prime_pow hqp]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, Finset.sum_range_succ', pow_zero, Nat.add_sub_cancel]
    exact Finset.dvd_sum (fun i _ => dvd_pow_self _ (Nat.succ_ne_zero i))
  have hu := hqp.factorization_pos_of_dvd (by omega : p-1 ≠ 0) hqp1
  have h0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
  have ht := (Nat.squarefree_iff_factorization_le_one h0).mp hG q
  have hmul := (common_factor hp (Nat.odd_iff.mpr (by omega)) (by omega) hpm hσ).2
  have hl := (Nat.factorization_le_iff_dvd hM
    (mul_ne_zero (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0)).mpr
    (show M ∣ sigma 1 (p^a) * (sigma 1 M).gcd M by rw [hmul]; exact dvd_mul_left _ _) q
  rw [Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne' h0,
    Finsupp.add_apply] at hl
  rw [hqp.pow_dvd_iff_le_factorization (by omega : j ≠ 0)]
  omega

end FormalDerivativeSylvester.EulerSupplier
