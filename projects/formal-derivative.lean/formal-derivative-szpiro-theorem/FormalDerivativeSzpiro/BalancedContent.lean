import FormalDerivativeSzpiro.BalancedGap

/-! The content bound uses any one prime of the difference. No fixed
prime, bound on the two input heights, or bound on the support is needed. -/
namespace FormalDerivative.Szpiro.PrimitiveDifference
open FreyPowers

variable (T : PrimitiveDifference)

private theorem content_at {p : ℕ} (hp : p ∈ T.C.natAbs.primeFactors) :
    p * content T.C.natAbs ∣ T.C.natAbs.factorization p * T.C.natAbs := by
  rw [← coeff_mul_prime]
  exact Nat.mul_dvd_mul_left _ (Finset.gcd_dvd hp)

/-- Bound the entire overhead after raising to k. At a prime p dividing
its own multiplicity, the missing k units are paid by k! or by C. -/
theorem content_power_dvd (hc : 2 < T.C.natAbs) {q : ℕ}
    (hq : q ∈ T.C.natAbs.primeFactors) (k : ℕ) :
    (absRad T.C * content T.C.natAbs)^k ∣
      (T.C.natAbs * T.C.natAbs.factorization q * k.factorial)^k * T.C.natAbs := by
  have hv := Int.natAbs_pos.mpr T.hc
  have hg := T.large_content_pos hc
  have hr := absRad_pos T.C
  have hk := Nat.factorial_pos k
  obtain ⟨hq',hd,hn⟩ := Nat.mem_primeFactors.mp hq
  have he : 0 < T.C.natAbs.factorization q := (hq'.dvd_iff_one_le_factorization hn).mp hd
  have hdg : content T.C.natAbs ∣ T.C.natAbs * T.C.natAbs.factorization q := by
    rw [mul_comm]
    exact dvd_trans (dvd_mul_left _ q) (T.content_at hq)
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  have hbase := (Nat.factorization_le_iff_dvd hg.ne' (by positivity)).mpr hdg p
  rw [Nat.factorization_mul hv.ne' he.ne',Finsupp.add_apply] at hbase
  rw [Nat.factorization_mul (by positivity) hv.ne',Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_mul hr.ne' hg.ne',
    Nat.factorization_mul (by positivity) hk.ne', Nat.factorization_mul hv.ne' he.ne']
  simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,absRad_order]
  split
  · rename_i hz
    apply le_trans _ (Nat.le_add_right _ _)
    exact Nat.mul_le_mul_left _ (by omega)
  · rename_i hz
    have hm : p ∈ T.C.natAbs.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact hz
    obtain ⟨hp,_,_⟩ := Nat.mem_primeFactors.mp hm
    by_cases h : p ∣ T.C.natAbs.factorization p
    · rcases le_total k p with hkp|hpk
      · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h
        rw [mul_add k 1,mul_one]
        have hx := Nat.mul_le_mul_left k (hbase.trans (Nat.le_add_right _
          (k.factorial.factorization p)))
        omega
      · have h1 := (hp.dvd_iff_one_le_factorization hk.ne').mp (Nat.dvd_factorial hp.pos hpk)
        exact (Nat.mul_le_mul_left k (by omega)).trans (Nat.le_add_right _ _)
    · have hs := (Nat.factorization_le_iff_dvd (Nat.mul_pos hp.pos hg).ne'
        (Nat.mul_ne_zero hz hv.ne')).mpr (T.content_at hm) p
      rw [Nat.factorization_mul hp.ne_zero hg.ne',Nat.factorization_mul hz hv.ne',
        Finsupp.add_apply,Finsupp.add_apply,hp.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd h] at hs
      exact (Nat.mul_le_mul_left k (by omega)).trans (Nat.le_add_right _ _)

theorem multiplicity_log {d : ℝ} (hd : 0 < d) {q : ℕ}
    (hq : q ∈ T.C.natAbs.primeFactors) :
    Real.log (T.C.natAbs.factorization q) ≤
      d * Real.log T.C.natAbs - Real.log (d * Real.log 2) - 1 := by
  obtain ⟨hp,hdiv,hne⟩ := Nat.mem_primeFactors.mp hq
  have he : 0 < T.C.natAbs.factorization q := (hp.dvd_iff_one_le_factorization hne).mp hdiv
  have hpow := (Nat.pow_le_pow_left hp.two_le (T.C.natAbs.factorization q)).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.ordProj_dvd T.C.natAbs q))
  have hx : Real.log ((2:ℝ)^(T.C.natAbs.factorization q)) ≤ Real.log T.C.natAbs :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow] at hx
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu := Real.log_le_sub_one_of_pos
    (show 0 < (d*Real.log 2)*(T.C.natAbs.factorization q : ℝ) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at hu
  linarith [mul_le_mul_of_nonneg_left hx hd.le]

end FormalDerivative.Szpiro.PrimitiveDifference
