import FormalDerivativeSzpiro.SlopeRigidity

/-! A sharp proper-divisor criterion. The constructive direction
satisfies the separation test as well as the short denominator bound. -/
namespace FormalDerivative.Szpiro.Slope

theorem proper_witness {k t : ℤ} (ht : 0 < t) (hk : k = 2*t^2) :
    let d := 2*k*t-1
    let e := 2*k*t+1
    let m := k*t-1
    1 < d ∧ 1 < e ∧ 2*k^3-1 = d*e ∧ t < k^2 ∧
      d ∣ m*k^2-t*(k^3-1) ∧ |e*t^2| < |m*k^2+t*(k^3-1)| ∧
      e*|k^2*t^2-m^2| = 2*k^3-1 := by
  dsimp only
  have ht1 : 1 ≤ t := ht
  have hkt : 2*t ≤ k := by nlinarith
  have hk2 : 2 ≤ k := by omega
  have hd : 1 < 2*k*t-1 := by nlinarith
  have he : 1 < 2*k*t+1 := by omega
  have hc : 2*k^3-1 = (2*k*t-1)*(2*k*t+1) := by
    linear_combination 2*k^2*hk
  refine ⟨hd,he,hc,by nlinarith,(divisor_congruence hc).mpr ⟨1,by ring⟩,?_,?_⟩
  · rw [abs_of_pos (show 0 < (2*k*t+1)*t^2 by positivity)]
    apply lt_of_lt_of_le _ (le_abs_self _)
    have hl : 4*t^2 ≤ k^2 := by nlinarith
    have hu := mul_le_mul_of_nonneg_left hl (by omega : 0 ≤ 2*k*t-1)
    have hv := mul_le_mul_of_nonneg_right (show 4*(2*k*t-1) ≥ 2*k*t+3 by omega)
      (sq_nonneg t)
    nlinarith
  · rw [show k^2*t^2-(k*t-1)^2 = 2*k*t-1 by ring,abs_of_pos (by omega),mul_comm]
    exact hc.symm

/-- The unrestricted forward implication covers all denominators.
The converse needs only a short one and does not use a zero determinant. -/
theorem proper_iff {k : ℤ} (hk : 2 ≤ k) :
    (∃ d e m n : ℤ, 1 < d ∧ 1 < e ∧ 2*k^3-1 = d*e ∧
      d ∣ m*k^2-n*(k^3-1) ∧ k^2*n^2-m^2 ≠ 0 ∧
      e*|k^2*n^2-m^2| < 2*(2*k^3-1)) ↔ ∃ t : ℤ, 0 < t ∧ k = 2*t^2 := by
  constructor
  · rintro ⟨d,e,m,n,hd,he,hc,hs,hz,hsmall⟩
    obtain ⟨t,ht,htk,_⟩ := low_cost_rigid hk hc hd he hs hz hsmall
    exact ⟨t,ht,htk⟩
  · rintro ⟨t,ht,heq⟩
    obtain ⟨hd,he,hc,_,hs,_,hcost⟩ := proper_witness ht heq
    have hpos : 0 < 2*k^3-1 := hc.symm ▸ mul_pos (by omega : 0 < 2*k*t-1)
      (by omega : 0 < 2*k*t+1)
    refine ⟨2*k*t-1,2*k*t+1,k*t-1,t,hd,he,hc,hs,?_,by linarith⟩
    intro hz
    rw [hz,abs_zero,mul_zero] at hcost
    omega

end FormalDerivative.Szpiro.Slope
