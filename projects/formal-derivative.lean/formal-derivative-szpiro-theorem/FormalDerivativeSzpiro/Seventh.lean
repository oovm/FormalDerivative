import FormalDerivativeSzpiro.PowerEscape

/-! An explicit test of the (3,2,7) case. The classification is external;
the attaining example does not use the classification. -/
namespace FormalDerivative.Szpiro

/-- Projection of Poonen--Schaefer--Stoll, Theorem 1.1, to the third coordinate. -/
def SeventhClassification : Prop :=
  ∀ a b c : ℤ, IsCoprime a b → c ≠ 0 → a^2 + b^3 = c^7 →
    c.natAbs = 1 ∨ c.natAbs = 2 ∨ c.natAbs = 17 ∨ c.natAbs = 65 ∨ c.natAbs = 113

def absRad (D : ℤ) : ℕ := ∏ p ∈ D.natAbs.primeFactors, p

private theorem rad_seventh (z : ℤ) (hz : Squarefree z.natAbs) :
    absRad (z^7) = z.natAbs := by
  rw [absRad, Int.natAbs_pow, Nat.primeFactors_pow _ (by decide : 7 ≠ 0)]
  exact Nat.prod_primeFactors_of_squarefree hz

/-- The coefficient 113 is sharp at slope six on this signed subfamily. -/
theorem seventh_bound (pss : SeventhClassification) (x y z : ℤ)
    (hcop : IsCoprime x y) (hz : z ≠ 0) (h : x^3-y^2 = z^7) :
    absRad (x^3-y^2) = z.natAbs ∧
      (x^3-y^2).natAbs ≤ 113 * absRad (x^3-y^2)^6 := by
  have hc := pss y (-x) (-z) hcop.symm.neg_right (neg_ne_zero.mpr hz)
    (by linear_combination -h)
  rw [Int.natAbs_neg] at hc
  have hsq : Squarefree z.natAbs := by
    rcases hc with h | h | h | h | h <;> rw [h]
    · exact squarefree_one
    · exact Nat.prime_two.squarefree
    · exact (show Nat.Prime 17 by norm_num).squarefree
    · rw [show (65 : ℕ) = 5 * 13 by decide, Nat.squarefree_mul_iff]
      exact ⟨by decide, (show Nat.Prime 5 by norm_num).squarefree,
        (show Nat.Prime 13 by norm_num).squarefree⟩
    · exact (show Nat.Prime 113 by norm_num).squarefree
  have hle : z.natAbs ≤ 113 := by omega
  rw [h,rad_seventh z hsq,Int.natAbs_pow,pow_succ',and_iff_right rfl]
  exact Nat.mul_le_mul_right _ hle

theorem seventh_attained :
    ∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ IsCoprime x y ∧ x^3-y^2 = z^7 ∧
      absRad (x^3-y^2) = 113 ∧ (x^3-y^2).natAbs = 113 * absRad (x^3-y^2)^6 := by
  have he : (-9262 : ℤ)^3 - 15312283^2 = (-113)^7 := by norm_num
  have hcop : IsCoprime ((-9262 : ℤ)^3) (15312283^2) := by
    exact ⟨65696645022056,222626894121,by norm_num⟩
  have hx := hcop.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0))
  have hy := hx.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
  refine ⟨-9262,15312283,-113,by norm_num,by norm_num,by norm_num,hy,he,?_⟩
  have hs : Squarefree (-113 : ℤ).natAbs := by
    rw [show (-113 : ℤ).natAbs = 113 by norm_num]
    exact (show Nat.Prime 113 by norm_num).squarefree
  rw [he,rad_seventh (-113) hs,Int.natAbs_pow]
  norm_num

end FormalDerivative.Szpiro
