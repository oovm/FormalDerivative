import FormalDerivativeSzpiro.SlopeTransfer

/-! Exact short-denominator barrier for the full modulus on a primitive family. -/
namespace FormalDerivative.Szpiro.Slope

theorem cusp_family (k : ℤ) :
    IsCoprime ((k^2)^3) ((k^3-1)^2) ∧ (k^2)^3-(k^3-1)^2 = 2*k^3-1 := by
  have hp : IsCoprime (k^2) (k^3-1) := ⟨k,-1,by ring⟩
  exact ⟨hp.pow_left.pow_right,by ring⟩

theorem cusp_congruence (k m n : ℤ) :
    2*k^3-1 ∣ m*k^2-n*(k^3-1) ↔ 2*k^3-1 ∣ m+k*n := by
  have hp : IsCoprime (2*k^3-1) (k^2) := ⟨-1,2*k,by ring⟩
  constructor
  · rintro ⟨t,ht⟩
    apply hp.dvd_of_dvd_mul_left
    exact ⟨t+n,by linear_combination ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨k^2*t-n,by linear_combination k^2*ht⟩

/-- Uniform in the numerator, including negative representatives. -/
theorem cusp_short {k m n : ℤ} (hk : 2 ≤ k) (hn : |n| < k^2)
    (hs : 2*k^3-1 ∣ m*k^2-n*(k^3-1)) (hz : k^2*n^2-m^2 ≠ 0) :
    (2*k-1)*(2*k^3-1) ≤ |k^2*n^2-m^2| := by
  have hne : m+k*n ≠ 0 := by
    intro h
    exact hz (by linear_combination (k*n-m)*h)
  have hdiv : 2*k^3-1 ∣ |m+k*n| := by
    have h := (cusp_congruence k m n).mp hs
    rcases le_total 0 (m+k*n) with hp|hp
    · rwa [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp]
      exact dvd_neg.mpr h
  have hd := Int.le_of_dvd (abs_pos.mpr hne) hdiv
  have hsmall : |n| ≤ k^2-1 := by omega
  have hgap : 2*k-1 ≤ |m-k*n| := by
    have ht := abs_add_le (m-k*n) (2*k*n)
    rw [show m-k*n+2*k*n = m+k*n by ring,abs_mul,abs_of_pos (by omega : 0 < 2*k)] at ht
    linarith [mul_le_mul_of_nonneg_left hsmall (by omega : 0 ≤ 2*k)]
  rw [show k^2*n^2-m^2 = -((m-k*n)*(m+k*n)) by ring,abs_neg,abs_mul]
  have hk3 : 0 ≤ 2*k^3-1 := by nlinarith [mul_nonneg (by omega : 0 ≤ k-2) (sq_nonneg k)]
  exact mul_le_mul hgap hd hk3 (abs_nonneg _)

/-- Both sides of the jump are attained at successive denominators. -/
theorem cusp_sharp {k : ℤ} (hk : 2 ≤ k) :
    let c := 2*k^3-1
    let y := k^3-1
    (c ∣ (y+k)*k^2-(k^2-1)*y) ∧
    |k^2*(k^2-1)^2-(y+k)^2| = (2*k-1)*c ∧
    (c ∣ y*k^2-k^2*y) ∧ |k^2*(k^2)^2-y^2| = c := by
  have hpos : 0 < 2*k^3-1 := by nlinarith [mul_nonneg (by omega : 0 ≤ k-2) (sq_nonneg k)]
  dsimp only
  refine ⟨⟨1,by ring⟩,?_,⟨0,by ring⟩,?_⟩
  · rw [show k^2*(k^2-1)^2-(k^3-1+k)^2 = -((2*k-1)*(2*k^3-1)) by ring,
      abs_neg,abs_of_pos (mul_pos (by omega) hpos)]
  · rw [show k^2*(k^2)^2-(k^3-1)^2 = 2*k^3-1 by ring,abs_of_pos hpos]

end FormalDerivative.Szpiro.Slope
