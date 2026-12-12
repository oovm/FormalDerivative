import FormalDerivativeSzpiro.SlopeBarrier

/-! A proper divisor of the cusp difference must pay its complementary
factor. Equality forces a pair of opposite residues. -/
namespace FormalDerivative.Szpiro.Slope

variable {k m n d e : ℤ}

theorem divisor_congruence (hc : 2*k^3-1 = d*e) :
    d ∣ m*k^2-n*(k^3-1) ↔ d ∣ m+k*n := by
  have hp : IsCoprime d (k^2) := ⟨-e,2*k,by linear_combination hc⟩
  constructor
  · rintro ⟨t,ht⟩
    apply hp.dvd_of_dvd_mul_left
    exact ⟨t+e*n,by linear_combination ht + n*hc⟩
  · rintro ⟨t,ht⟩
    exact ⟨k^2*t-e*n,by linear_combination k^2*ht - n*hc⟩

/-- The quotient is integral; a nonzero cost below twice the baseline
must therefore equal the baseline, with both other factors units. -/
theorem divisor_units (hc : 2*k^3-1 = d*e) (hd : 1 < d) (he : 1 < e)
    (hs : d ∣ m*k^2-n*(k^3-1)) (hz : k^2*n^2-m^2 ≠ 0)
    (hsmall : e*|k^2*n^2-m^2| < 2*(2*k^3-1)) :
    e*|k^2*n^2-m^2| = 2*k^3-1 ∧ |m+k*n| = d ∧ |m-k*n| = 1 := by
  obtain ⟨q,hq⟩ := (divisor_congruence hc).mp hs
  have hf : k^2*n^2-m^2 = -(d*q*(m-k*n)) := by rw [← hq]; ring
  have hd0 : 0 < d := by omega
  have he0 : 0 < e := by omega
  have hfac : e*|k^2*n^2-m^2| = d*e*(|q| * |m-k*n|) := by
    rw [hf,abs_neg,abs_mul,abs_mul,abs_of_pos hd0]
    ring
  have hlt : |q| * |m-k*n| < 2 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hd0 he0).le
    rw [← hfac,mul_comm (d*e),← hc]
    exact hsmall
  have hpos : 0 < |q| * |m-k*n| := by
    apply pos_of_mul_pos_right _ (mul_pos hd0 he0).le
    rw [← hfac]
    exact mul_pos he0 (abs_pos.mpr hz)
  have hone : |q| * |m-k*n| = 1 := by omega
  have hq1 : |q| = 1 := by
    have h := Int.le_of_dvd (by decide : (0:ℤ) < 1) (show |q| ∣ 1 from ⟨_,hone.symm⟩)
    have hp := pos_of_mul_pos_left hpos (abs_nonneg _)
    omega
  rw [hq1,one_mul] at hone
  rw [hfac,hq1,hone,hq,abs_mul,abs_of_pos hd0,hq1,hc]
  simp

theorem divisor_residues (hc : 2*k^3-1 = d*e)
    (hm : |m+k*n| = d) (hr : |m-k*n| = 1) :
    (2*k ∣ d-1) ∧ (2*k ∣ e+1) ∨ (2*k ∣ e-1) ∧ (2*k ∣ d+1) := by
  have h : 2*k ∣ d-1 ∨ 2*k ∣ d+1 := by
    have sign (a b : ℤ) (hab : |a| = b) : a = b ∨ a = -b := by
      rcases le_total 0 a with h|h
      · rw [abs_of_nonneg h] at hab
        exact Or.inl hab
      · rw [abs_of_nonpos h] at hab
        exact Or.inr (by omega)
    have hm' := sign _ _ hm
    have hr' := sign _ _ hr
    rcases hm' with hu|hu <;> rcases hr' with hv|hv
    · exact Or.inl ⟨n,by linear_combination -hu + hv⟩
    · exact Or.inr ⟨n,by linear_combination -hu + hv⟩
    · exact Or.inr ⟨-n,by linear_combination hu - hv⟩
    · exact Or.inl ⟨-n,by linear_combination hu - hv⟩
  rcases h with ⟨q,hq⟩|⟨q,hq⟩
  · exact Or.inl ⟨⟨q,hq⟩,⟨k^2-q*e,by linear_combination -hc - e*hq⟩⟩
  · exact Or.inr ⟨⟨e*q-k^2,by linear_combination hc + e*hq⟩,⟨q,hq⟩⟩

end FormalDerivative.Szpiro.Slope
