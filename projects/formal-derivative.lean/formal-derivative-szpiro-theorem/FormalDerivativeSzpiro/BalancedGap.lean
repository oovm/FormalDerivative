import FormalDerivativeSzpiro.BalancedTriple

/-! The gap cannot vanish in the constructed direction once |C| > 2.
Every integral logarithmic gap detects the full repeated part of C. -/
namespace FormalDerivative.Szpiro.PrimitiveDifference
open FreyPowers

variable (T : PrimitiveDifference)

theorem unequal_of_large (hc : 2 < T.C.natAbs) : T.A.natAbs ≠ T.B.natAbs := by
  intro h
  have hab := T.coprime_entries.1
  rw [h,Nat.coprime_self] at hab
  have := T.rel
  omega

theorem large_content_pos (hc : 2 < T.C.natAbs) : 0 < content T.C.natAbs := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show T.C.natAbs ≠ 1 by omega)
  have hv := Int.natAbs_pos.mpr T.hc
  have h := (hp.dvd_iff_one_le_factorization hv.ne').mp hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hv.ne'⟩
  have he : 0 < coeff p T.C.natAbs :=
    Nat.mul_pos h (Nat.div_pos (Nat.le_of_dvd hv hd) hp.pos)
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hm) he

theorem gap_nonzero (hc : 2 < T.C.natAbs) :
    ∃ z : ℤ, T.HasGap z ∧ 0 < z ∧ z.natAbs = T.commonIndex * content T.C.natAbs := by
  have hk := T.commonIndex_pos (T.unequal_of_large hc)
  have hg := T.large_content_pos hc
  exact ⟨_,T.gap_attained,by positivity,by rw [Int.natAbs_mul]; simp⟩

theorem derivative_rad_dvd {D : ℕ → ℤ} (hD : Leibniz D) :
    T.C ∣ (absRad T.C : ℤ) * D T.C.natAbs := by
  rw [hD.expand (Int.natAbs_ne_zero.mpr T.hc), Finset.mul_sum]
  apply Finset.dvd_sum
  intro p hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  have hr : p ∣ absRad T.C := Finset.dvd_prod_of_mem (fun q => q) hp
  have he : T.C.natAbs ∣ absRad T.C * coeff p T.C.natAbs := by
    obtain ⟨a,ha⟩ := hr
    rw [ha,mul_comm p, mul_assoc, coeff_mul_prime]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [← mul_assoc, ← Nat.cast_mul]
  apply dvd_mul_of_dvd_left
  simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using he

theorem gap_dvd {z : ℤ} (hz : T.HasGap z) : T.C.natAbs ∣ absRad T.C * z.natAbs := by
  obtain ⟨D,u,v,hD,_,_,hc,rfl⟩ := hz
  have h := T.derivative_rad_dvd hD
  rw [hc] at h
  have hs : T.C.sign * T.C.sign = 1 := by
    rcases lt_or_gt_of_ne T.hc with h|h
    · rw [Int.sign_eq_neg_one_of_neg h]; decide
    · rw [Int.sign_eq_one_of_pos h]; decide
  have hx : T.C ∣ (absRad T.C : ℤ) * (T.A*u - T.B*v) := by
    have h' := dvd_mul_of_dvd_right h T.C.sign
    rw [mul_left_comm T.C.sign, ← mul_assoc T.C.sign, hs, one_mul] at h'
    exact h'
  have hy : T.C ∣ T.A * ((absRad T.C : ℤ) * (u-v)) := by
    obtain ⟨b,hb⟩ := hx
    refine ⟨b - absRad T.C * v,?_⟩
    linear_combination hb - (absRad T.C : ℤ) * v * T.rel
  have hac : IsCoprime T.C T.A := Int.isCoprime_iff_nat_coprime.mpr T.coprime_entries.2.1.symm
  have hdiv := Int.natAbs_dvd_natAbs.mpr (hac.dvd_of_dvd_mul_left hy)
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using hdiv

theorem gap_lower {z : ℤ} (hz : T.HasGap z) (h0 : z ≠ 0) :
    T.C.natAbs ≤ absRad T.C * z.natAbs :=
  Nat.le_of_dvd (Nat.mul_pos (absRad_pos _) (Int.natAbs_pos.mpr h0)) (T.gap_dvd hz)

end FormalDerivative.Szpiro.PrimitiveDifference
