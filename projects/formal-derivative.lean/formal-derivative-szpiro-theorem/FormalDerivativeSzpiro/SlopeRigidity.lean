import FormalDerivativeSzpiro.SlopeDivisor

/-! The two compatible residues determine the factorization, up to order. -/
namespace FormalDerivative.Szpiro.Slope

variable {k d e : ℤ}

theorem opposite_factors (hk : 2 ≤ k) (hc : 2*k^3-1 = d*e)
    (hd : 1 < d) (he : 1 < e) (ha : 2*k ∣ d-1) (hb : 2*k ∣ e+1) :
    ∃ t : ℤ, 0 < t ∧ k = 2*t^2 ∧ d = 2*k*t+1 ∧ e = 2*k*t-1 := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hk' : 0 < 2*k := by omega
  have hu' : 0 < u := pos_of_mul_pos_right (by rw [← hu]; omega) hk'.le
  have hv' : 0 < v := pos_of_mul_pos_right (by rw [← hv]; omega) hk'.le
  have hd' : d = 2*k*u+1 := by omega
  have he' : e = 2*k*v-1 := by omega
  have hbig : 2*k^3-1 < (2*k^2-1)*(2*k-1) := by
    have hp : 0 < (k-1)*(k^2-1) := mul_pos (by omega) (by nlinarith)
    linarith
  have hu0 : u < k := by
    by_contra! h
    have h₁ : 2*k^2-1 ≤ d := by linarith [mul_le_mul_of_nonneg_left h hk'.le]
    have h₂ : 2*k-1 ≤ e := by nlinarith
    exact hbig.not_ge ((mul_le_mul h₁ h₂ (by omega) (by omega)).trans_eq hc.symm)
  have hv0 : v < k := by
    by_contra! h
    have h₁ : 2*k^2-1 ≤ e := by linarith [mul_le_mul_of_nonneg_left h hk'.le]
    have h₂ : 2*k-1 ≤ d := by nlinarith
    exact hbig.not_ge ((mul_le_mul h₁ h₂ (by omega) (by omega)).trans_eq
      ((mul_comm e d).trans hc.symm))
  have hdiff : u-v = k*(2*u*v-k) := by
    apply mul_left_cancel₀ hk'.ne'
    rw [hd',he'] at hc
    linear_combination hc
  have hz : 2*u*v-k = 0 := by
    rcases lt_trichotomy (2*u*v-k) 0 with h|h|h
    · have hm := mul_le_mul_of_nonneg_left (show 2*u*v-k ≤ -1 by omega) (by omega : 0 ≤ k)
      linarith
    · exact h
    · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ 2*u*v-k by omega) (by omega : 0 ≤ k)
      linarith
  rw [hz,mul_zero] at hdiff
  have huv := sub_eq_zero.mp hdiff
  subst v
  exact ⟨u,hu',by nlinarith,hd',he'⟩

theorem low_cost_rigid {m n : ℤ} (hk : 2 ≤ k) (hc : 2*k^3-1 = d*e)
    (hd : 1 < d) (he : 1 < e) (hs : d ∣ m*k^2-n*(k^3-1)) (hz : k^2*n^2-m^2 ≠ 0)
    (hsmall : e*|k^2*n^2-m^2| < 2*(2*k^3-1)) :
    ∃ t : ℤ, 0 < t ∧ k = 2*t^2 ∧
      ((d = 2*k*t+1 ∧ e = 2*k*t-1) ∨ (e = 2*k*t+1 ∧ d = 2*k*t-1)) := by
  obtain ⟨_,hm,hr⟩ := divisor_units hc hd he hs hz hsmall
  rcases divisor_residues hc hm hr with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨t,ht,hk,hh⟩ := opposite_factors hk hc hd he ha hb
    exact ⟨t,ht,hk,Or.inl hh⟩
  · obtain ⟨t,ht,hk,hh⟩ := opposite_factors hk (hc.trans (mul_comm d e)) he hd ha hb
    exact ⟨t,ht,hk,Or.inr hh⟩

end FormalDerivative.Szpiro.Slope
