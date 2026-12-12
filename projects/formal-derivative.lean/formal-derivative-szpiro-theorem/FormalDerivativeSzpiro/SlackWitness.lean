import FormalDerivativeSzpiro.CongruentPowers
import FormalDerivativeSzpiro.EndpointTriple

/-! Large multiplicity on the same difference whose real size is controlled. -/
namespace FormalDerivative.Szpiro.Endpoint

theorem repeated_five {n m d k : ℕ} {C : ℤ} (hd : 0 < d) (hq : 5^k ∣ d)
    (he : C.natAbs = 108*2^n*3^m*d^4) : 5^k * absRad C ≤ 30*d := by
  obtain ⟨t,rfl⟩ := hq
  have ht : 0 < t := Nat.pos_of_mul_pos_left hd
  have h30 : 30 ∣ 30*t := dvd_mul_right _ _
  have h : C.natAbs ∣ (30*t)^(3+n+m+(k+1)*4) := by
    rw [he,pow_add,pow_add,pow_add,pow_mul]
    have ha : 108 ∣ (30*t)^3 := dvd_trans (by decide : 108 ∣ 30^3) (pow_dvd_pow_of_dvd h30 _)
    have hb : 2^n ∣ (30*t)^n := pow_dvd_pow_of_dvd (dvd_trans (by decide) h30) _
    have hc : 3^m ∣ (30*t)^m := pow_dvd_pow_of_dvd (dvd_trans (by decide) h30) _
    have he' : 5^k*t ∣ (30*t)^(k+1) := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_trans (by decide) h30) _) (dvd_mul_left _ _)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul ha hb) hc)
      (pow_dvd_pow_of_dvd he' _)
  have hs := Nat.primeFactors_mono h (by positivity)
  rw [Nat.primeFactors_pow _ (by omega)] at hs
  have hr : absRad C ≤ 30*t := Nat.le_of_dvd (by positivity)
    ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans (Nat.prod_primeFactors_dvd _))
  exact (Nat.mul_le_mul_left (5^k) hr).trans_eq (by ring)

/-- The discriminant, support, and exponent bounds all refer to one triple. -/
theorem slack_witness (k : ℕ) :
    ∃ (T : PrimitiveDifference) (u v : ℤ) (d : ℕ),
      T.A = u^3 ∧ T.B = v^2 ∧ 2 < T.C.natAbs ∧ 0 < d ∧ d^6 ≤ T.C.natAbs ∧
      5^k * absRad T.C ≤ 30*d ∧ absRad T.C ≤ 6*3^(5^k) := by
  obtain ⟨n,m,hn,hm,hq,hx,hy,h5⟩ :=
    congruent_powers (q := 5^k) (by positivity)
      ((by decide : Nat.Coprime 2 5).pow_right k) ((by decide : Nat.Coprime 3 5).pow_right k)
  let d := ((2:ℤ)^n - 3^m).natAbs
  obtain ⟨hd,T,u,v,ha,hb,hc,hr⟩ := power_triple hn hm
  change 0 < d at hd
  change T.C.natAbs = 108*2^n*3^m*d^4 at hc
  change absRad T.C ≤ 6*d at hr
  have hx' : (2:ℤ)^n < 2*3^m := by exact_mod_cast hx
  have hy' : (3:ℤ)^m < 2*2^n := by exact_mod_cast hy
  have h2 : d ≤ 2^n := by
    have h : (d:ℤ) ≤ 2^n := by
      rw [show (d:ℤ) = |(2:ℤ)^n - 3^m| from Int.natCast_natAbs _]
      exact abs_le.mpr ⟨by linarith,by linarith [show (0:ℤ) < 3^m by positivity]⟩
    exact_mod_cast h
  have h3 : d ≤ 3^m := by
    have h : (d:ℤ) ≤ 3^m := by
      rw [show (d:ℤ) = |(2:ℤ)^n - 3^m| from Int.natCast_natAbs _]
      exact abs_le.mpr ⟨by linarith [show (0:ℤ) < 2^n by positivity],by linarith⟩
    exact_mod_cast h
  refine ⟨T,u,v,d,ha,hb,?_,hd,?_,repeated_five hd h5 hc,
    hr.trans (Nat.mul_le_mul_left _ (h3.trans (Nat.pow_le_pow_right (by decide) hq)))⟩
  · rw [hc, mul_assoc, mul_assoc]
    exact lt_of_lt_of_le (by decide : 2 < 108) (Nat.le_mul_of_pos_right _ (by positivity))
  · rw [hc,show d^6 = d*d*d^4 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (h2.trans (Nat.le_mul_of_pos_left _ (by decide))) h3)

end FormalDerivative.Szpiro.Endpoint
