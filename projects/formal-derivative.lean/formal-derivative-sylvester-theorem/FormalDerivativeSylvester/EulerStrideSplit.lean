import FormalDerivativeSylvester.EulerStrideOrder

/-!
# Composite lengths with exactly one residual prime

For any nontrivial split, either the prefix or the strided factor must
be a pure power. The stride bounds the return in both cases.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem prime_remainder_block {p x y : ℕ}
    (h : (x*y / p^(x*y).factorization p).Prime) :
    (∃ b : ℕ, x = p^b) ∨ (∃ b : ℕ, y = p^b) := by
  rw [Nat.ordCompl_mul] at h
  by_cases hx : x / p^x.factorization p = 1
  · exact Or.inl ⟨_,by simpa only [hx,mul_one] using (Nat.ordProj_mul_ordCompl_eq_self x p).symm⟩
  have hy : y / p^y.factorization p = 1 := by
    by_contra hn
    exact Nat.not_prime_mul hx hn h
  exact Or.inr ⟨_,by simpa only [hy,mul_one] using (Nat.ordProj_mul_ordCompl_eq_self y p).symm⟩

theorem stride_split_order {p a j q k n e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (ha : a+1 = 2*j) (he : e+1 = k*n) (hk : 1 < k) (hn : 1 < n)
    (hr : (sigma 1 (q^e) / p^(sigma 1 (q^e)).factorization p).Prime) :
    (sigma 1 (p^a)).factorization q + (p-1).factorization q ≤ k + j.factorization q := by
  rw [split_length_product hq hk he] at hr
  rcases prime_remainder_block hr with ⟨b,hb⟩ | ⟨b,hb⟩
  · have h := pure_return_order hp hq hq2 ha (by omega : 0 < k-1) hb
    omega
  · exact pure_stride_order hp hq hq2 ha (by omega) hn hb

theorem composite_stride_budget {p a j M q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ M.primeFactors) (hc : ¬ (M.factorization q+1).Prime)
    (hr : (residual p M q).Prime) :
    5 + (p-1).factorization q ≤ j.factorization q + ((sigma 1 M).gcd M).factorization q ∧
    2*(M.factorization q+1) + 3*(p-1).factorization q ≤
      3*(j.factorization q + ((sigma 1 M).gcd M).factorization q + 1) ∧
    p ∣ sigma 1 (q^M.factorization q) := by
  obtain ⟨hqp,hqd,hM⟩ := Nat.mem_primeFactors.mp hq
  have hq2 : q ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hqd
  have hpos := hqp.factorization_pos_of_dvd hM hqd
  have hev := Nat.isSquare_iff_even_factorization.mp hsq q hqp
  obtain ⟨k,hk,hk2,hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt
    (by omega : 2 ≤ M.factorization q+1)).mp hc
  have hko := Nat.odd_iff.mp (hev.add_one.of_dvd_nat hk)
  obtain ⟨n,hn⟩ := hk
  have hno := Nat.odd_iff.mp (hev.add_one.of_dvd_nat (show n ∣ M.factorization q+1 by
    rw [hn]; exact dvd_mul_left _ _))
  have hn2 : 1 < n := by
    by_contra! hle
    have hle' := Nat.mul_le_mul_left k hle
    rw [mul_one] at hle'
    omega
  have hsep := Nat.mul_le_mul_left k (show 3 ≤ n by omega)
  have horder := stride_split_order hp hqp hq2 ha hn hk2 hn2 hr
  have hG0 := (Nat.gcd_pos_of_pos_right (sigma 1 M) (Nat.pos_of_ne_zero hM)).ne'
  have hs0 := (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne'
  have he := (common_factor hp (Nat.odd_iff.mpr (by omega)) hp2 hpm hσ).2
  have hle := (Nat.factorization_le_iff_dvd hM (mul_ne_zero hs0 hG0)).mpr
    (show M ∣ sigma 1 (p^a) * (sigma 1 M).gcd M by rw [he]; exact dvd_mul_left _ _) q
  rw [Nat.factorization_mul hs0 hG0,Finsupp.add_apply] at hle
  refine ⟨by omega,by omega,?_⟩
  by_contra hnot
  have hprime : (sigma 1 (q^M.factorization q)).Prime := by
    unfold residual at hr
    simpa only [Nat.factorization_eq_zero_of_not_dvd hnot,pow_zero,Nat.div_one] using hr
  rw [split_length_product hqp hk2 hn] at hprime
  have hgt := one_lt_pow₀ hqp.one_lt (by omega : k-1 ≠ 0)
  have hgt' : 1 < ∑ i ∈ Finset.range n, (q^k)^i := by
    apply lt_of_lt_of_le (b := (q^k)^1)
    · rw [pow_one]; exact one_lt_pow₀ hqp.one_lt (by omega)
    · exact Finset.single_le_sum (f := fun i => (q^k)^i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hn2)
  exact Nat.not_prime_mul (hgt.trans (sigma_gt hgt)).ne' hgt'.ne' hprime

theorem composite_stride_cost {p a j M q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a+1 = 2*j) (ho : Odd M) (hsq : IsSquare M) (hpm : p.Coprime M)
    (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q ∈ M.primeFactors) (hc : ¬ (M.factorization q+1).Prime)
    (hr : (residual p M q).Prime) :
    5 + (p-1).factorization q ≤ j.factorization q + ((sigma 1 M).gcd M).factorization q :=
  (composite_stride_budget hp hp2 ha ho hsq hpm hσ hq hc hr).1

end FormalDerivativeSylvester.EulerSupplier
