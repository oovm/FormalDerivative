import FormalDerivativeSylvester.EulerSupplier

/-!
# The positive-sign return at an Euler half-length

For m = q^s dividing x - 1, the return to x through σ(q^e) has one
exception to the bound 3s ≤ e. It forces x = m² + m + 1 exactly.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

private theorem short_positive {x C m : ℕ}
    (hx : Odd x) (hx1 : 1 < x) (hc : Even C) (hm : Odd m) (hm1 : 1 < m)
    (hd : m ∣ x-1) (hc1 : m ∣ C+1)
    (hmod : m*m ∣ x*C+1) (hs : x*C+1 ≤ m*(m*m)) :
    x = m*m + m + 1 ∧ C+1 = m := by
  have hx2 : 0 < x-1 := by omega
  have hmpos : 0 < m := by omega
  have hC : m ≤ C+1 := Nat.le_of_dvd (by omega) hc1
  have hX : m ≤ x-1 := Nat.le_of_dvd hx2 hd
  have hxx : 2*m ≤ x-1 := by
    obtain ⟨a, ha⟩ := hd
    have ha2 : 2 ≤ a := by
      by_contra! hh
      have := Nat.odd_iff.mp hx
      have := Nat.odd_iff.mp hm
      interval_cases a <;> simp at ha <;> omega
    rw [ha, mul_comm 2]
    exact Nat.mul_le_mul_left _ ha2
  have abs : m*m ∣ (x-1)*(C+1) := mul_dvd_mul hd hc1
  have eq : x*C+1+(x-1) = (x-1)*(C+1)+(C+1) := by
    have h : x-1+1 = x := by omega
    nlinarith [congrArg (fun z => z*C) h]
  have congr : x-1 ≡ C+1 [MOD m*m] := by
    calc
      _ ≡ x*C+1+(x-1) [MOD m*m] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr hmod).symm.add_right (x-1)
      _ = (x-1)*(C+1)+(C+1) := eq
      _ ≡ C+1 [MOD m*m] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr abs).add_right (C+1)
  have hne : x-1 ≠ C+1 := by
    obtain ⟨a, ha⟩ := hc
    obtain ⟨b, hb⟩ := hx
    omega
  have hlarge : m*m ≤ x-1 := by
    by_contra! hh
    have hsmall : C+1 < m*m := by
      by_contra! h
      nlinarith [Nat.mul_le_mul (show 2*m ≤ x by omega)
        (show m*m ≤ C+1 from h), Nat.mul_le_mul_left m (show 4 ≤ m*m by nlinarith)]
    exact hne (congr.eq_of_lt_of_lt hh hsmall)
  have he : C+1 = m := by
    by_contra! h
    have h2 : 2*m ≤ C+1 := by
      obtain ⟨a, ha⟩ := hc1
      have ha2 : 2 ≤ a := by
        by_contra! hh
        interval_cases a <;> simp at ha
        omega
      rw [ha, mul_comm 2]
      exact Nat.mul_le_mul_left _ ha2
    nlinarith [Nat.mul_le_mul_left (m*m) (show m+1 ≤ C by omega)]
  rw [he] at congr
  have hlow : m*m + m ≤ x-1 := by
    have heq := (Nat.modEq_iff_dvd' hX).mp congr.symm
    have hgt : 0 < x-1-m := by omega
    have := Nat.le_of_dvd hgt heq
    omega
  have hhigh : x ≤ m*m+m+1 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < C by omega)
    nlinarith [congrArg (fun z => (m*m+m+1)*z) he]
  exact ⟨by omega, he⟩

theorem positive_return {x q e s : ℕ} (hx : Odd x) (hx1 : 1 < x)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : x ∣ sigma 1 (q^e)) (hr : q^s ∣ x-1) :
    3*s ≤ e ∨ (e+1 = 3*s ∧ x = q^s*q^s + q^s + 1) := by
  by_cases h : 3*s ≤ e
  · exact Or.inl h
  right
  obtain ⟨a, ha⟩ := hd
  let m := q^s
  let C := a*(q-1)
  have hm : Odd m := (hq.odd_of_ne_two hq2).pow
  have hm1 : 1 < m := one_lt_pow₀ hq.one_lt (by omega : s ≠ 0)
  have hg := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_lt.le, ← sigma_one_apply_prime_pow hq, ha, mul_assoc] at hg
  have he : x*C+1 = q^(e+1) := hg
  have hc : Even C := by
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
    exact Even.mul_left (show Even (q-1) from ⟨b, by omega⟩) a
  have hx0 : m ≤ x-1 := Nat.le_of_dvd (by omega) hr
  have hc0 : 0 < C := by
    have he1 : 1 < q^(e+1) := one_lt_pow₀ hq.one_lt (by omega)
    by_contra! hn
    rw [show C=0 by omega, mul_zero, zero_add] at he
    exact he1.ne he
  have hs : s ≤ e+1 := by
    apply (Nat.pow_le_pow_iff_right hq.one_lt).mp
    rw [← he]
    exact hx0.trans (by have := Nat.le_mul_of_pos_right x hc0; omega)
  have hc1 : m ∣ C+1 := by
    have hdiv : m ∣ x*C+1 := he.symm ▸ (pow_dvd_pow q hs)
    have hdiff := Nat.dvd_sub hdiv (dvd_mul_of_dvd_left hr C)
    rw [Nat.sub_mul, one_mul] at hdiff
    rwa [show x*C+1-(x*C-C) = C+1 by have := Nat.le_mul_of_pos_left C (by omega : 0 < x); omega] at hdiff
  have hmc := Nat.le_of_dvd (by omega : 0 < C+1) hc1
  have hmid : s+s ≤ e+1 := by
    apply (Nat.pow_le_pow_iff_right hq.one_lt).mp
    rw [← he, pow_add]
    change m*m ≤ _
    nlinarith [Nat.mul_le_mul (show m+1 ≤ x by omega) (show m ≤ C+1 by omega),
      Nat.mul_le_mul_left (m+1) (show m ≤ C+1 by omega)]
  have hm2 : m*m ∣ x*C+1 := by
    rw [he, show m*m = q^(s+s) by rw [pow_add]]
    exact pow_dvd_pow _ hmid
  have hsize : x*C+1 ≤ m*(m*m) := by
    rw [he, show m*(m*m) = q^(s+(s+s)) by simp [m, pow_add]]
    exact Nat.pow_le_pow_right hq.pos (by omega)
  obtain ⟨hex, hec⟩ := short_positive hx hx1 hc hm hm1 hr hc1 hm2 hsize
  refine ⟨?_, hex⟩
  apply (Nat.pow_right_injective hq.one_lt)
  change q^(e+1) = q^(3*s)
  rw [← he, show 3*s = s+(s+s) by omega, pow_add, pow_add, hex]
  change (m*m+m+1)*C+1 = m*(m*m)
  rw [← hec]
  ring

/-- When the exceptional value occurs, the supplier cannot contain
another factor p: any such factor must divide both m - 1 and 3. -/
theorem exceptional_exact {p q j e s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hj : 0 < j) (hq : q.Prime) (he : e+1 = 3*s)
    (hx : p^j = q^s*q^s + q^s + 1) :
    ¬ p^(j+1) ∣ sigma 1 (q^e) := by
  intro h
  let m := q^s
  have hg := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_lt.le, ← sigma_one_apply_prime_pow hq,
    he, show 3*s = s+(s+s) by omega, pow_add, pow_add] at hg
  obtain ⟨b, hb⟩ := h
  rw [hb, pow_succ] at hg
  have hc : p * (b*(q-1)) + 1 = m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j)
    calc
      _ = p^j*p*b*(q-1) + p^j := by ring
      _ = p^j*m := by
        change p^j*p*b*(q-1)+1=m*(m*m) at hg
        change p^j=m*m+m+1 at hx
        nlinarith [congrArg (fun z => z*m) hx]
  have hd : p ∣ m*m+m+1 := by
    change p ∣ q^s*q^s + q^s + 1
    rw [← hx]
    exact dvd_pow_self _ hj.ne'
  rw [← hc] at hd
  have h3 : p ∣ 3 := by
    have eq : (p*(b*(q-1))+1)*(p*(b*(q-1))+1)+(p*(b*(q-1))+1)+1 =
        p * ((b*(q-1)) * (p*(b*(q-1))+3)) + 3 := by ring
    rw [eq, Nat.dvd_add_right (dvd_mul_right _ _)] at hd
    exact hd
  have := Nat.le_of_dvd (by decide : 0 < 3) h3
  omega

/-- For an odd q, all of the q-power in the Euler sum lies on a single
side of the half-length factorization of p^(2j) - 1. -/
theorem split_half {p q j e s : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hq2 : q ≠ 2) (he : e+1 = 2*j)
    (hr : q^s ∣ sigma 1 (p^e)) :
    q^s ∣ p^j+1 ∨ q^s ∣ p^j-1 := by
  have hg := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_lt.le, ← sigma_one_apply_prime_pow hp,
    he, two_mul, pow_add] at hg
  have h1 : 1 ≤ p^j := Nat.one_le_pow _ _ hp.pos
  have eq : (p^j-1)*(p^j+1) = sigma 1 (p^e)*(p-1) := by
    have hh : p^j-1+1 = p^j := by omega
    nlinarith [congrArg (fun z => z*(p^j+1)) hh]
  have hd : q^s ∣ (p^j-1)*(p^j+1) := by
    rw [eq]
    exact dvd_mul_of_dvd_left hr _
  by_cases h : q ∣ p^j-1
  · have hn : ¬q ∣ p^j+1 := by
      intro hc
      have hdiff := Nat.dvd_sub hc h
      rw [show p^j+1-(p^j-1)=2 by omega] at hdiff
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiff)
    exact Or.inr (((hq.coprime_iff_not_dvd.mpr hn).pow_left s).dvd_of_dvd_mul_right hd)
  · exact Or.inl (((hq.coprime_iff_not_dvd.mpr h).pow_left s).dvd_of_dvd_mul_left hd)

/-- The length of the Euler half is only one possible return exponent.
Any shorter signed return gives the same conclusion at its own threshold. -/
theorem signed_return {p q d e s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hd : 0 < d) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpow : p^d ∣ sigma 1 (q^e)) (hsign : q^s ∣ p^d+1 ∨ q^s ∣ p^d-1) :
    3*s ≤ e ∨ (e+1 = 3*s ∧ p^d = q^s*q^s + q^s + 1 ∧
      ¬ p^(d+1) ∣ sigma 1 (q^e)) := by
  have ho : Odd (p^d) := (hp.odd_of_ne_two (by omega)).pow
  rcases hsign with h | h
  · exact Or.inl (return_cost ho hq hq2 hpow h)
  · rcases positive_return ho (one_lt_pow₀ hp.one_lt hd.ne') hq hq2 hpow h with hle | ⟨he, hx⟩
    · exact Or.inl hle
    · exact Or.inr ⟨he, hx, exceptional_exact hp h5 hd hq he hx⟩

/-- For a shorter supply, retain the nonzero congruence of the actual
cofactor C. Its even parity prevents equality with the odd residual power.
No assumption that p is prime or that any integer is perfect is needed. -/
theorem short_supply {p q b d e s C : ℕ} (hp : Odd p)
    (he : s ≤ e+1) (hb : b ≤ d) (hc : Even C) (hC : p^b*C+1 = q^(e+1))
    (hsign : q^s ∣ p^d+1 ∨ q^s ∣ p^d-1) :
    (C ≡ p^(d-b) [MOD q^s] ∨ C + p^(d-b) ≡ 0 [MOD q^s]) ∧
    q^s ≤ C + p^(d-b) := by
  let m := q^s
  let z := p^(d-b)
  have hpo : 0 < p := by have := Nat.odd_iff.mp hp; omega
  have hz : 0 < z := pow_pos hpo _
  have hzodd : Odd z := hp.pow
  have hf : p^d*C+z ≡ 0 [MOD m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have hm : m ∣ p^b*C+1 := by rw [hC]; exact pow_dvd_pow q he
    have eq : p^d*C+z = (p^b*C+1)*z := by
      have heq : p^b*z = p^d := by
        unfold z
        rw [← pow_add, Nat.add_sub_of_le hb]
      rw [← heq]
      ring
    rw [eq]
    exact dvd_mul_of_dvd_left hm _
  rcases hsign with h | h
  · have hc' : C ≡ z [MOD m] := by
      have h0 : (p^d+1)*C ≡ 0 [MOD m] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h C)
      rw [add_mul, one_mul] at h0
      exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (h0.trans hf.symm)
    refine ⟨Or.inl hc', ?_⟩
    change m ≤ C + z
    by_contra! hlt
    have hx := hc'.eq_of_lt_of_lt (by omega) (by omega)
    obtain ⟨a, ha⟩ := hc
    obtain ⟨b', hb'⟩ := hzodd
    omega
  · have ho : 1 ≡ p^d [MOD m] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hpo)).mpr h
    have hc' : C+z ≡ 0 [MOD m] := by
      simpa only [one_mul] using ((ho.mul_right C).add_right z).trans hf
    exact ⟨Or.inr hc', Nat.le_of_dvd (by change 0 < C + z; omega)
      (Nat.modEq_zero_iff_dvd.mp hc')⟩

/-- From the actual two divisor sums, with no sign or multiplicity
assumptions on the remaining primes. -/
theorem half_return {p q j a e s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hj : 0 < j) (hq : q.Prime) (hq2 : q ≠ 2) (ha : a+1 = 2*j)
    (hd : p^j ∣ sigma 1 (q^e)) (hr : q^s ∣ sigma 1 (p^a)) :
    3*s ≤ e ∨ (e+1 = 3*s ∧ p^j = q^s*q^s + q^s + 1 ∧
      ¬ p^(j+1) ∣ sigma 1 (q^e)) := by
  exact signed_return hp h5 hj hq hq2 hd (split_half hp hq hq2 ha hr)

end FormalDerivativeSylvester.EulerSupplier
