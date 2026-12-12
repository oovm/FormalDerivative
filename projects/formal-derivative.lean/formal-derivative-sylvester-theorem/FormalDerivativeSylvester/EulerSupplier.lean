import FormalDerivativeSylvester.IntEulerForm

/-!
# Recovering a supplier of the Euler prime from the residual factor

Write σ(R)/(2R) in lowest terms.  If the two missing blocks are p and q^e,
and p divides σ(q^e), cancellation leaves a nontrivial power of q upstairs.
The q-coordinate of the product rule records exactly how much was cancelled.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

def numerator (R : ℕ) := sigma 1 R / Nat.gcd (sigma 1 R) (2 * R)
def denominator (R : ℕ) := 2 * R / Nat.gcd (sigma 1 R) (2 * R)

theorem sigma_gt {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  rw [sigma_one_apply]
  have hs : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by omega : 1 ≠ n)] at h
  omega

theorem numerator_gt_one {R : ℕ} (hr : 1 < R) (hd : sigma 1 R < 2 * R) :
    1 < numerator R := by
  have hs := sigma_gt hr
  let g := Nat.gcd (sigma 1 R) (2 * R)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hu : g * numerator R = sigma 1 R := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : g * denominator R = 2 * R := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  by_contra! h
  have hle : sigma 1 R ≤ g := by
    rw [← hu]
    simpa using Nat.mul_le_mul_left g h
  have hg_le : g ≤ sigma 1 R := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hv2 : denominator R < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    omega
  interval_cases denominator R <;> simp at hv <;> omega

theorem reduced_balance {R B C : ℕ} (hr : 0 < R) (h : sigma 1 R * C = 2 * R * B) :
    numerator R * C = denominator R * B := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right (sigma 1 R)
    (by omega : 0 < 2 * R))
  unfold numerator denominator
  rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact h

theorem numerator_dvd {R B C : ℕ} (hr : 0 < R) (h : sigma 1 R * C = 2 * R * B) :
    numerator R ∣ B := by
  have hc : Nat.Coprime (numerator R) (denominator R) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by omega))
  apply hc.dvd_of_dvd_mul_left
  exact ⟨C, (reduced_balance hr h).symm⟩

/-- A prime power cannot supply its own prime. -/
theorem sigma_coprime {q e : ℕ} (hq : q.Prime) : q.Coprime (sigma 1 (q^e)) := by
  rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ', pow_zero]
  simp_rw [pow_succ', ← Finset.mul_sum]
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have h1 := (Nat.dvd_add_right (dvd_mul_right q (∑ i ∈ Finset.range e, q ^ i))).mp hd
  exact hq.not_dvd_one h1

/-- A fully specified product. The other primes are left inside R. -/
structure Pair (R p q e : ℕ) : Prop where
  residual : 1 < R
  prime_p : p.Prime
  prime_q : q.Prime
  distinct : p ≠ q
  coprime_p : p.Coprime R
  coprime_q : q.Coprime R
  odd_q : q ≠ 2
  exponent : 0 < e
  perfect : sigma 1 (R * (p * q ^ e)) = 2 * (R * (p * q ^ e))
  supplier : p ∣ sigma 1 (q ^ e)

namespace Pair

variable {R p q e : ℕ} (h : Pair R p q e)
include h

theorem balance :
    sigma 1 R * ((p+1) * sigma 1 (q^e)) = 2 * R * (p * q^e) := by
  have hp : sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using
      (sigma_one_apply_prime_pow (i := 1) h.prime_p)
  have he := h.perfect
  rw [isMultiplicative_sigma.map_mul_of_coprime
      (h.coprime_p.symm.mul_right (h.coprime_q.symm.pow_right _)),
    isMultiplicative_sigma.map_mul_of_coprime
      (((Nat.coprime_primes h.prime_p h.prime_q).mpr h.distinct).pow_right _),
    hp, ← mul_assoc 2] at he
  exact he

theorem deficient : sigma 1 R < 2 * R := by
  have hq := h.prime_q.one_lt
  have he : 1 < q^e := one_lt_pow₀ hq h.exponent.ne'
  have hs : p * q^e < (p + 1) * sigma 1 (q^e) :=
    Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (sigma_gt he)
  have hz := h.prime_p.pos
  have hr := h.residual
  by_contra! hge
  exact (lt_irrefl _) ((Nat.mul_lt_mul_of_pos_left hs (by omega : 0 < 2 * R)).trans_le
    ((Nat.mul_le_mul_right _ hge).trans h.balance.le))

theorem numerator_power : ∃ k, 0 < k ∧ k ≤ e ∧ numerator R = q ^ k := by
  obtain ⟨C, hc⟩ := h.supplier
  have hb := h.balance
  rw [hc] at hb
  have hx : sigma 1 R * ((p + 1) * C) = 2 * R * q ^ e := by
    apply Nat.eq_of_mul_eq_mul_left h.prime_p.pos
    calc
      _ = sigma 1 R * ((p + 1) * (p * C)) := by ring
      _ = _ := hb
      _ = _ := by ring
  obtain ⟨k, hke, heq⟩ := (Nat.dvd_prime_pow h.prime_q).mp
    (numerator_dvd (by have := h.residual; omega) hx)
  have hu := numerator_gt_one h.residual h.deficient
  refine ⟨k, ?_, hke, heq⟩
  by_contra! hk
  simp [heq, show k = 0 by omega] at hu

theorem multiplicity_balance :
    (sigma 1 R).factorization q + (p+1).factorization q = e := by
  have hr := h.residual
  have hs := sigma_gt hr
  have hq := h.prime_q.pos
  have hp := h.prime_p.pos
  have hsq := sigma_gt (one_lt_pow₀ h.prime_q.one_lt h.exponent.ne')
  have h2 : ¬ q ∣ 2 := fun d => h.odd_q ((Nat.prime_dvd_prime_iff_eq h.prime_q Nat.prime_two).mp d)
  have hqp : ¬ q ∣ p := fun d => h.distinct ((Nat.prime_dvd_prime_iff_eq h.prime_q h.prime_p).mp d).symm
  have he := congrArg (fun x : ℕ => x.factorization q) h.balance
  change (sigma 1 R * ((p+1) * sigma 1 (q^e))).factorization q =
    (2 * R * (p * q^e)).factorization q at he
  rw [Nat.factorization_mul (by omega : sigma 1 R ≠ 0)
      (by positivity : (p+1)*sigma 1 (q^e) ≠ 0),
    Nat.factorization_mul (Nat.succ_ne_zero p) (by omega),
    Nat.factorization_mul (by positivity : 2 * R ≠ 0) (by positivity : p * q^e ≠ 0),
    Nat.factorization_mul (by decide : 2 ≠ 0) (by omega),
    Nat.factorization_mul h.prime_p.ne_zero (pow_ne_zero _ h.prime_q.ne_zero)] at he
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2,
    Nat.factorization_eq_zero_of_not_dvd hqp,
    Nat.factorization_eq_zero_of_not_dvd (h.prime_q.coprime_iff_not_dvd.mp h.coprime_q),
    Nat.factorization_eq_zero_of_not_dvd (h.prime_q.coprime_iff_not_dvd.mp
      (sigma_coprime (e := e) h.prime_q)), h.prime_q.factorization_pow, Finsupp.single_eq_same,
    zero_add, add_zero] at he
  exact he

theorem recover :
    numerator R = q ^ (sigma 1 R).factorization q ∧
    0 < (sigma 1 R).factorization q := by
  obtain ⟨k, hk, _, hu⟩ := h.numerator_power
  have hr := h.residual
  have hs := sigma_gt hr
  have h2 : ¬ q ∣ 2 := fun d => h.odd_q ((Nat.prime_dvd_prime_iff_eq h.prime_q Nat.prime_two).mp d)
  have hc := (h.prime_q.coprime_iff_not_dvd.mpr h2).mul_right h.coprime_q
  have hn := h.prime_q.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right (sigma 1 R) (2 * R)) hc)
  have he : (numerator R).factorization q = (sigma 1 R).factorization q := by
    unfold numerator
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, tsub_zero]
  rw [hu, h.prime_q.factorization_pow, Finsupp.single_eq_same] at he
  exact ⟨he ▸ hu, he ▸ hk⟩

theorem unique_supplier {p' q' e' : ℕ} (h' : Pair R p' q' e') : q = q' := by
  obtain ⟨k, hk, _, hu⟩ := h.numerator_power
  obtain ⟨l, _, _, hv⟩ := h'.numerator_power
  have hd : q ∣ q' ^ l := (hu.symm.trans hv) ▸ dvd_pow_self q hk.ne'
  exact (Nat.prime_dvd_prime_iff_eq h.prime_q h'.prime_q).mp (h.prime_q.dvd_of_dvd_pow hd)

end Pair
private theorem geom_le {q : ℕ} (hq : 3 ≤ q) (e : ℕ) :
    2 * (∑ i ∈ Finset.range (e+1), q ^ i) < 3 * q^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have := Nat.mul_le_mul_right (q^e) hq
    nlinarith

/-- No preliminary choice of a supplier or of a residual factor is needed. -/
theorem extract {p M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : Odd M)
    (hcop : p.Coprime M) (hσ : sigma 1 (p * M) = 2 * (p * M)) :
    ∃ R q e, M = q^e * R ∧ Pair R p q e := by
  have hM0 : M ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  have hsp : sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using
      (sigma_one_apply_prime_pow (i := 1) hp)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsp] at hσ
  have hpd : p ∣ sigma 1 M := by
    apply (hp.coprime_iff_not_dvd.mpr (show ¬p ∣ p+1 by
      rw [Nat.dvd_add_right (dvd_refl p)]; exact hp.not_dvd_one)).dvd_of_dvd_mul_left
    rw [hσ]
    exact dvd_mul_of_dvd_right (dvd_mul_right p M) _
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hM0] at hpd
  obtain ⟨q, hqm, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hqd := (Nat.mem_primeFactors.mp hqm).2.1
  have hq2 : q ≠ 2 := by
    intro h
    apply hm.not_two_dvd_nat
    exact h ▸ hqd
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have he := hq.factorization_pos_of_dvd hM0 hqd
  let e := M.factorization q
  let R := M / q^e
  have hR : M = q^e * R := (Nat.ordProj_mul_ordCompl_eq_self M q).symm
  have hRp : 0 < R := Nat.ordCompl_pos q hM0
  have hqR : q.Coprime R := Nat.coprime_ordCompl hq hM0
  have hR1 : 1 < R := by
    by_contra! hsmall
    have hh : M = q ^ e := by rw [hR, show R = 1 by omega, mul_one]
    rw [hh, sigma_one_apply_prime_pow hq] at hσ
    have hb := geom_le hq3 e
    have hlt := Nat.mul_lt_mul_of_pos_left hb (by omega : 0 < p+1)
    have hlt' := Nat.mul_le_mul_right (q^e) h5
    have hpos : 0 < q^e := pow_pos hq.pos _
    nlinarith
  have hne : p ≠ q := fun h => hp.coprime_iff_not_dvd.mp hcop (h ▸ hqd)
  have hpR := Nat.Coprime.of_dvd_right (show R ∣ M by rw [hR]; exact dvd_mul_left _ _) hcop
  refine ⟨R, q, e, hR, hR1, hp, hq, hne, hpR, hqR, hq2, he, ?_, ?_⟩
  · rw [← mul_assoc, mul_comm R, mul_assoc, mul_comm R, ← hR,
      isMultiplicative_sigma.map_mul_of_coprime hcop, hsp]
    exact hσ
  · rw [sigma_one_apply_prime_pow hq]
    simpa only [mul_one] using hd

/-- The residual numerator determines the supplier and its exact contribution.
The other contribution is read from p + 1, not guessed from the support. -/
theorem residual_constraint {p M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : Odd M)
    (hcop : p.Coprime M) (hσ : sigma 1 (p * M) = 2 * (p * M)) :
    ∃ R q e k s, M = q^e * R ∧ Pair R p q e ∧ 0 < k ∧
      numerator R = q^k ∧ k = (sigma 1 R).factorization q ∧
      s = (p+1).factorization q ∧ e = k+s ∧
      denominator R * q^s = sigma 1 (q^e) + sigma 1 (q^e) / p := by
  obtain ⟨R, q, e, he, h⟩ := extract hp h5 hm hcop hσ
  obtain ⟨hu, hk⟩ := h.recover
  refine ⟨R, q, e, _, _, he, h, hk, hu, rfl, rfl, h.multiplicity_balance.symm, ?_⟩
  let k := (sigma 1 R).factorization q
  let s := (p+1).factorization q
  have hb := reduced_balance (by have := h.residual; omega : 0 < R) h.balance
  have hq := h.prime_q.pos
  have hmul := Nat.mul_div_cancel' h.supplier
  have hke : q^e = q^k * q^s := by rw [← pow_add, show k+s=e from h.multiplicity_balance]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p * q^k from Nat.mul_pos hp.pos (pow_pos hq _))
  calc
    _ = denominator R * (p * q^e) := by
      change p * q^k * (denominator R * q^s) = _
      rw [hke]
      ring
    _ = numerator R * ((p+1) * sigma 1 (q^e)) := hb.symm
    _ = _ := by
      rw [hu]
      change q^k * _ = p * q^k * _
      calc
        _ = p * q^k * sigma 1 (q^e) + q^k * sigma 1 (q^e) := by ring
        _ = p * q^k * sigma 1 (q^e) + q^k * (p * (sigma 1 (q^e) / p)) := by
          rw [hmul]
        _ = _ := by ring

/-- Removing the prime pair leaves a denominator strictly larger than
the geometric sum attached to the recovered numerator. -/
theorem denominator_gap {R p q e : ℕ} (h : Pair R p q e) :
    sigma 1 (numerator R) < denominator R := by
  let k := (sigma 1 R).factorization q
  let s := (p+1).factorization q
  have hr := h.residual
  have hq := h.prime_q.pos
  have hp := h.prime_p.pos
  have hb := reduced_balance (by omega : 0 < R) h.balance
  have he : e = k+s := h.multiplicity_balance.symm
  have hk : numerator R = q^k := h.recover.1
  have hf : sigma 1 (q^k) * q^s ≤ sigma 1 (q^e) := by
    rw [he, sigma_one_apply_prime_pow h.prime_q, sigma_one_apply_prime_pow h.prime_q,
      Finset.sum_mul]
    simp_rw [← pow_add]
    rw [show k+s+1 = s+(k+1) by omega, Finset.sum_range_add (fun i => q ^ i) s (k+1)]
    simp_rw [add_comm s]
    exact Nat.le_add_left _ _
  have hpow : q^e = q^k * q^s := by rw [he, pow_add]
  have hs := sigma_gt (one_lt_pow₀ h.prime_q.one_lt h.exponent.ne')
  have hx : p * (denominator R * q^s) = (p+1) * sigma 1 (q^e) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq k)
    calc
      _ = denominator R * (p * q^e) := by rw [hpow]; ring
      _ = _ := by rw [← hb, hk]
  rw [hk]
  apply Nat.lt_of_mul_lt_mul_right (a := q^s)
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  rw [hx]
  exact (Nat.mul_le_mul_left _ hf).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega))

/-- If m divides p+1, the opposite factors of p*C + 1 cannot both
fit below the same modulus m*l. Here C is even and p is odd. -/
private theorem incompatible_lifts {p C m l : ℕ}
    (hp : Odd p) (hc : Even C) (hm : Odd m) (hm1 : 1 < m)
    (hmP : m ∣ p+1) (hl : l ∣ m)
    (hmod : m*l ∣ p*C+1) (hsize : p*C+1 ≤ m*(m*l)) : False := by
  have hm0 : 0 < m := by omega
  have hp0 : 0 < p := by have := Nat.odd_iff.mp hp; omega
  have hmle : m ≤ p+1 := Nat.le_of_dvd (by omega) hmP
  have hmp : m ≤ p := by
    have := Nat.odd_iff.mp hm
    have := Nat.odd_iff.mp hp
    omega
  have hmc : m ∣ p*C+1 := dvd_trans (dvd_mul_right _ _) hmod
  have hc0 : C ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_add, Nat.dvd_one] at hmc
    omega
  have hc2 : 2 ≤ C := by obtain ⟨a, ha⟩ := hc; omega
  obtain ⟨d, hd⟩ : ∃ d, C = d+1 := ⟨C-1, by omega⟩
  have hmd : m ∣ d := by
    have hh := Nat.dvd_sub (dvd_mul_of_dvd_left hmP C) hmc
    rwa [show (p+1)*C - (p*C+1) = d by rw [hd, add_mul, one_mul]; omega] at hh
  have hmdle := Nat.le_of_dvd (by omega : 0 < d) hmd
  have hx : p+1 < m*l := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    nlinarith
  have hy : d < m*l := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    nlinarith
  have hxy : m*l ∣ (p+1)*d := mul_dvd_mul hmP (dvd_trans hl hmd)
  have eq : p*C+1+d = (p+1)*d+(p+1) := by rw [hd]; ring
  have hcon : d ≡ p+1 [MOD m*l] := by
    calc
      d ≡ p*C+1+d [MOD m*l] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr hmod).symm.add_right d
      _ = (p+1)*d+(p+1) := eq
      _ ≡ p+1 [MOD m*l] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr hxy).add_right (p+1)
  have he := hcon.eq_of_lt_of_lt hy hx
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := hp
  omega

/-- A bound independent of R, of the number of primes, and of the
multiplicity of p in the supplied sum. -/
theorem return_cost {p q e s : ℕ} (hp : Odd p) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : p ∣ sigma 1 (q^e)) (hr : q^s ∣ p+1) : 3*s ≤ e := by
  by_contra! hn
  have hqodd := hq.odd_of_ne_two hq2
  have hg := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_lt.le, ← sigma_one_apply_prime_pow hq] at hg
  obtain ⟨a, ha⟩ := hd
  let C := a*(q-1)
  have hpc : p*C+1 = q^(e+1) := by
    rw [ha, mul_assoc] at hg
    exact hg
  have hce : Even C := by
    obtain ⟨b, hb⟩ := hqodd
    exact Even.mul_left (show Even (q-1) from ⟨b, by omega⟩) a
  have hs0 : 0 < s := by omega
  have hpm : q^s ≤ p+1 := Nat.le_of_dvd (by omega) hr
  have hmq : 1 < q^s := one_lt_pow₀ hq.one_lt hs0.ne'
  have hc0 : C ≠ 0 := by
    intro h
    have hgt : 1 < q^(e+1) := one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero e)
    rw [h, mul_zero, zero_add] at hpc
    exact hgt.ne hpc
  have hse : s ≤ e+1 := by
    apply (Nat.pow_le_pow_iff_right hq.one_lt).mp
    rw [← hpc]
    exact hpm.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right p (by omega)) 1)
  let i := min s (e+1-s)
  refine incompatible_lifts (m := q^s) (l := q^i) hp hce hqodd.pow hmq hr
    (pow_dvd_pow q (min_le_left _ _)) ?_ ?_
  · rw [hpc, ← pow_add]
    exact pow_dvd_pow q (by unfold i; omega)
  · rw [hpc, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hq.pos (by unfold i; omega)

/-- In a single-supplier completion the other prime powers account for
at least two thirds of the entire exponent of q. -/
theorem Pair.residual_share {R p q e : ℕ} (h : Pair R p q e) (hp : Odd p) :
    2*e ≤ 3*(sigma 1 R).factorization q := by
  have := return_cost hp h.prime_q h.odd_q h.supplier (Nat.ordProj_dvd (p+1) q)
  have := h.multiplicity_balance
  omega

end FormalDerivativeSylvester.EulerSupplier
