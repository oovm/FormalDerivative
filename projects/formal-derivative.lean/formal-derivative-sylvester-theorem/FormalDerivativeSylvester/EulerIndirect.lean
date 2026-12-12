import FormalDerivativeSylvester.EulerOneWay

/-!
# The residual divisor sum at a one-way Euler prime

Start from the same perfect integer throughout. When the Euler prime is
5 mod 8, a prime q from its plus half receives an odd contribution from
the remaining square. That square must also supply the entire Euler power.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

private theorem plus_factor {p a j : ℕ} (hp : p.Prime) (ha : a+1 = 2*j) :
    sigma 1 (p^a) = (p^j+1) * (∑ i ∈ Finset.range j, p^i) := by
  rw [sigma_one_apply_prime_pow hp, ha, two_mul, Finset.sum_range_add,
    add_mul, one_mul, Finset.mul_sum]
  simp_rw [pow_add]
  rw [add_comm]

private theorem plus_order {p a j q : ℕ} (hp : p.Prime) (ha : a+1 = 2*j)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p^j+1) :
    (sigma 1 (p^a)).factorization q = (p^j+1).factorization q := by
  let U := ∑ i ∈ Finset.range j, p^i
  have hn : ¬ q ∣ U := by
    intro h
    have hg := geom_sum_mul_add (p-1) j
    rw [Nat.sub_add_cancel hp.one_lt.le] at hg
    rw [← hg, add_assoc, Nat.dvd_add_right (dvd_mul_of_dvd_left h _)] at hd
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hu : U ≠ 0 := fun h => hn (by rw [h]; exact dvd_zero _)
  rw [plus_factor hp ha, Nat.factorization_mul (Nat.succ_ne_zero _) hu,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, add_zero]

private theorem residual_order {p q a e R : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hne : p ≠ q)
    (hR : R ≠ 0) (hqr : q.Coprime R)
    (hb : sigma 1 (p^a) * (sigma 1 (q^e) * sigma 1 R) = 2 * (p^a * (q^e * R))) :
    (sigma 1 (p^a)).factorization q + (sigma 1 R).factorization q = e := by
  have h2 : ¬q ∣ 2 := fun d => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d)
  have hqp : ¬q ∣ p^a := fun d => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow d)).symm
  have hsp := (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne'
  have hsq := (sigma_pos 1 _ (pow_ne_zero e hq.ne_zero)).ne'
  have hsr := (sigma_pos 1 _ hR).ne'
  have hpa := pow_ne_zero a hp.ne_zero
  have hqe := pow_ne_zero e hq.ne_zero
  have h := congrArg (fun n : ℕ => n.factorization q) hb
  change (sigma 1 (p^a) * (sigma 1 (q^e) * sigma 1 R)).factorization q =
    (2 * (p^a * (q^e * R))).factorization q at h
  rw [Nat.factorization_mul hsp (mul_ne_zero hsq hsr), Nat.factorization_mul hsq hsr,
    Nat.factorization_mul (by decide : 2 ≠ 0) (mul_ne_zero hpa (mul_ne_zero hqe hR)),
    Nat.factorization_mul hpa (mul_ne_zero hqe hR), Nat.factorization_mul hqe hR] at h
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2,
    Nat.factorization_eq_zero_of_not_dvd hqp, hq.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hqr),
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp
      (sigma_coprime (e := e) hq)), zero_add, add_zero] using h

/-- After removing both full powers, the reduced numerator records both
missing primes. The denominator is determined by the same two sums. -/
private theorem reduced_pair {p q a e k s R : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : R ≠ 0) (he : e = k+s) (hs : s = (sigma 1 (p^a)).factorization q)
    (hn : ¬ p ∣ sigma 1 (q^e)) (hpr : p.Coprime (2*R)) (hqr : q.Coprime (2*R))
    (hb : sigma 1 (p^a) * (sigma 1 (q^e) * sigma 1 R) = 2 * (p^a * (q^e * R))) :
    numerator R = p^a * q^k ∧
    denominator R = (sigma 1 (p^a) / q^s) * sigma 1 (q^e) := by
  let T := sigma 1 (p^a) / q^s
  have ht : sigma 1 (p^a) = q^s * T := by
    unfold T
    rw [hs]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have htq : q.Coprime T := by
    unfold T
    rw [hs]
    exact Nat.coprime_ordCompl hq (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne'
  have htp := Nat.Coprime.of_dvd_right (show T ∣ sigma 1 (p^a) by
    rw [ht]; exact dvd_mul_left _ _) (sigma_coprime hp)
  have hc : (p^a*q^k).Coprime (T * sigma 1 (q^e)) :=
    ((htp.mul_right (hp.coprime_iff_not_dvd.mpr hn)).pow_left a).mul_left
      ((htq.mul_right (sigma_coprime hq)).pow_left k)
  have hbal : sigma 1 R * (T * sigma 1 (q^e)) = 2*R * (p^a*q^k) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos s)
    rw [ht, he, pow_add] at hb
    rw [he, pow_add]
    convert hb using 1 <;> ring
  have h1 := numerator_dvd (Nat.pos_of_ne_zero hr) hbal
  have h2 : p^a*q^k ∣ sigma 1 R := hc.dvd_of_dvd_mul_right (by
    rw [hbal]; exact dvd_mul_left _ _)
  have h3 : p^a*q^k ∣ numerator R := by
    apply (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right (sigma 1 R) (2*R))
      ((hpr.pow_left a).mul_left (hqr.pow_left k))).dvd_of_dvd_mul_left
    unfold numerator
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hu := Nat.dvd_antisymm h1 h3
  refine ⟨hu, ?_⟩
  have h := reduced_balance (Nat.pos_of_ne_zero hr) hbal
  rw [hu, mul_comm (denominator R)] at h
  exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos k)) h).symm

/-- Retain the specified prime q, including when its entire exponent
comes from the Euler sum and the residual order is zero. -/
theorem residual_at_plus {p a j M q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a+1 = 2*j) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p^j+1)
    (hn : ∀ e : ℕ, Even e → ¬ p ∣ sigma 1 (q^e)) :
    ∃ e R k : ℕ, M = q^e * R ∧ q.Coprime R ∧ Even e ∧
      e = k + (p^j+1).factorization q ∧ k = (sigma 1 R).factorization q ∧
      ¬ p ∣ sigma 1 (q^e) ∧ numerator R = p^a*q^k ∧
      denominator R = (sigma 1 (p^a) / q^((p^j+1).factorization q)) * sigma 1 (q^e) := by
  let e := M.factorization q
  let R := M / q^e
  have hR : M = q^e*R := (Nat.ordProj_mul_ordCompl_eq_self M q).symm
  have hr : R ≠ 0 := (Nat.ordCompl_pos q hM).ne'
  have hqr : q.Coprime R := Nat.coprime_ordCompl hq hM
  have hpr := Nat.Coprime.of_dvd_right (show R ∣ M by rw [hR]; exact dvd_mul_left _ _) hpm
  have he : Even e := by
    obtain ⟨m,hm⟩ := hsq
    unfold e
    rw [hm, ← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact even_two_mul _
  have hne : p ≠ q := by
    intro heq
    have hj0 : j ≠ 0 := by omega
    rw [← heq, Nat.dvd_add_right (dvd_pow_self p hj0)] at hd
    exact hp.not_dvd_one hd
  have hb : sigma 1 (p^a) * (sigma 1 (q^e) * sigma 1 R) = 2 * (p^a * (q^e * R)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hpm.pow_left a), hR,
      isMultiplicative_sigma.map_mul_of_coprime (hqr.pow_left e)] at hσ
    exact hσ
  let s := (p^j+1).factorization q
  let k := (sigma 1 R).factorization q
  have hs : s = (sigma 1 (p^a)).factorization q := (plus_order hp ha hq hq2 hd).symm
  have heq : e = k+s := by
    rw [hs, add_comm]; exact (residual_order hp hq hq2 hne hr hqr hb).symm
  have hp2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have hq2' := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact ⟨e,R,k,hR,hqr,he,heq,rfl,hn e he,
    reduced_pair hp hq hr heq hs (hn e he) (hp2.mul_right hpr) (hq2'.mul_right hqr) hb⟩

/-- In particular the prime q cannot occur just in the Euler sum. It
receives an odd contribution from the *same* R that supplies p^a. -/
theorem indirect_return {p a j M : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hj : Odd j) (ha : a+1 = 2*j) (hM : M ≠ 0) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    ∃ q e R s k : ℕ, q.Prime ∧ q % 4 = 3 ∧ M = q^e * R ∧ q.Coprime R ∧
      Even e ∧ Odd s ∧ Odd k ∧ e = k+s ∧
      s = (p^j+1).factorization q ∧ k = (sigma 1 R).factorization q ∧
      ¬ p ∣ sigma 1 (q^e) ∧ numerator R = p^a*q^k ∧
      denominator R = (sigma 1 (p^a) / q^s) * sigma 1 (q^e) := by
  obtain ⟨q,hq,hq4,hd,ho,hn⟩ := one_way_witness hp hp8 hj
  obtain ⟨e,R,k,hR,hqr,he,heq,hkq,hno,hu,hv⟩ :=
    residual_at_plus hp (by omega) ha hM hsq hpm hσ hq (by omega) hd hn
  have hk : Odd k := by
    rw [Nat.odd_iff] at ho ⊢
    rw [Nat.even_iff] at he
    omega
  exact ⟨q,e,R,_,k,hq,hq4,hR,hqr,he,ho,hk,heq,rfl,hkq,hno,hu,hv⟩

end FormalDerivativeSylvester.EulerSupplier
