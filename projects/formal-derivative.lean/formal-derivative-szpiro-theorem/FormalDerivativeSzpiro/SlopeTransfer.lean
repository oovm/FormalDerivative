import FormalDerivativeSzpiro.FactorBudget

/-! Transfer a congruence at a divisor of the same difference to
a quadratic expression, including the potentially singular case. -/
namespace FormalDerivative.Szpiro.Slope

variable {a b x y m n d e : ℤ}

theorem quadratic_dvd (hc : a*x^3-b*y^2 = d*e) (hp : IsCoprime d x)
    (hs : d ∣ m*x-n*y) : d ∣ a*x*n^2-b*m^2 := by
  obtain ⟨k,hk⟩ := hs
  apply (hp.pow_right : IsCoprime d (x^2)).dvd_of_dvd_mul_left
  refine ⟨e*n^2 - b*k*(m*x+n*y),?_⟩
  linear_combination n^2 * hc - b*(m*x+n*y)*hk

/-- If the quadratic expression vanishes then the complementary
factor of the original difference pays for the other linear factor. -/
theorem zero_forces (hc : a*x^3-b*y^2 = d*e) (hd : d ≠ 0)
    (hs : d ∣ m*x-n*y) (hz : a*x*n^2-b*m^2 = 0) :
    b*(m*x+n*y) ∣ e*n^2 := by
  obtain ⟨k,hk⟩ := hs
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ hd
  linear_combination x^2 * hz - n^2 * hc + b*(m*x+n*y)*hk

theorem transfer (hc : a*x^3-b*y^2 = d*e) (hd : d ≠ 0) (he : e ≠ 0)
    (hp : IsCoprime d x) (hs : d ∣ m*x-n*y) (hn : n ≠ 0)
    (hsep : (e*n^2).natAbs < (b*(m*x+n*y)).natAbs) :
    (d*e).natAbs ≤ e.natAbs*(a*x*n^2-b*m^2).natAbs := by
  have hz : a*x*n^2-b*m^2 ≠ 0 := by
    intro hz
    exact hsep.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero he (pow_ne_zero 2 hn)))
      (Int.natAbs_dvd_natAbs.mpr (zero_forces hc hd hs hz)))
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
    (Int.natAbs_dvd_natAbs.mpr (quadratic_dvd hc hp hs))
  rw [Int.natAbs_mul,mul_comm d.natAbs]
  exact Nat.mul_le_mul_left _ hl

end FormalDerivative.Szpiro.Slope
