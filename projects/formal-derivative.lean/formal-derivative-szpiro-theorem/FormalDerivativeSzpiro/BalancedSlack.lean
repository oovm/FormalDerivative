import FormalDerivativeSzpiro.BalancedContent

/-! Uniform comparison with the repeated part of an arbitrary difference.
Only the slack, not the heights of A and B, enters the constant. -/
namespace FormalDerivative.Szpiro.PrimitiveDifference
open FreyPowers

theorem content_log {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, ∀ T : PrimitiveDifference, 2 < T.C.natAbs →
      Real.log (absRad T.C) + Real.log (content T.C.natAbs) ≤
        (1+d)*Real.log T.C.natAbs + B := by
  have hd' := half_pos hd
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(d/2))
  have hk1 : 1 < (k:ℝ)*(d/2) := (div_lt_iff₀ hd').mp hk
  have hk0 := lt_trans (by positivity : (0:ℝ) < 1/(d/2)) hk
  refine ⟨Real.log k.factorial - Real.log (d/2*Real.log 2) - 1,?_⟩
  intro T hc
  obtain ⟨q,hq,hdq⟩ := Nat.exists_prime_and_dvd (show T.C.natAbs ≠ 1 by omega)
  have hv := Int.natAbs_pos.mpr T.hc
  have hm := Nat.mem_primeFactors.mpr ⟨hq,hdq,hv.ne'⟩
  have he : 0 < T.C.natAbs.factorization q := (hq.dvd_iff_one_le_factorization hv.ne').mp hdq
  have hr := absRad_pos T.C
  have hg := T.large_content_pos hc
  have hf := Nat.factorial_pos k
  have hs := Nat.le_of_dvd (by positivity) (T.content_power_dvd hc hm k)
  have h : Real.log (((absRad T.C : ℝ)*content T.C.natAbs)^k) ≤
      Real.log (((T.C.natAbs : ℝ)*T.C.natAbs.factorization q*k.factorial)^k*T.C.natAbs) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hs)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  have hx : 0 ≤ Real.log T.C.natAbs := Real.log_nonneg (by exact_mod_cast hv)
  apply le_of_mul_le_mul_left _ hk0
  linarith [mul_le_mul_of_nonneg_right hk1.le hx,
    mul_le_mul_of_nonneg_left (T.multiplicity_log hd' hm) hk0.le]

theorem gap_log_lower (T : PrimitiveDifference) {z : ℤ} (hz : T.HasGap z) (h0 : z ≠ 0) :
    Real.log T.C.natAbs ≤ Real.log (absRad T.C) + Real.log z.natAbs := by
  have hr := absRad_pos T.C
  have hp := Int.natAbs_pos.mpr h0
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr T.hc)
    (by exact_mod_cast T.gap_lower hz h0)

theorem gap_window {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, ∀ T : PrimitiveDifference, 2 < T.C.natAbs →
      ∃ z : ℤ, T.HasGap z ∧ 0 < z ∧
        Real.log T.C.natAbs ≤ Real.log (absRad T.C) + Real.log z.natAbs ∧
        Real.log (absRad T.C) + Real.log z.natAbs ≤ (1+d)*Real.log T.C.natAbs + B := by
  obtain ⟨B,hB⟩ := content_log (half_pos hd)
  refine ⟨B + (d/2*Real.log 2 - Real.log (d/2*Real.log 2) - 1),?_⟩
  intro T hc
  obtain ⟨z,hz,hp,he⟩ := T.gap_nonzero hc
  refine ⟨z,hz,hp,T.gap_log_lower hz hp.ne',?_⟩
  have hk := T.commonIndex_pos (T.unequal_of_large hc)
  have hg := T.large_content_pos hc
  rw [he,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  linarith [hB T hc,T.commonIndex_log (half_pos hd) (T.unequal_of_large hc)]

end FormalDerivative.Szpiro.PrimitiveDifference
