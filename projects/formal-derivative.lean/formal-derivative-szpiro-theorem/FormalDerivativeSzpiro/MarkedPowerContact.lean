import FormalDerivativeSzpiro.MarkedPowerCriterion

/-! At a unit the common depth of two power contacts is exactly the
contact at their gcd, even when the residue characteristic divides a degree. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem contact_dvd_le (P : Place K) {x : K} (hu : P.valuation K x = 1)
    {m n : ℕ} (h : m ∣ n) :
    P.valuation K (1-x^n) ≤ P.valuation K (1-x^m) := by
  obtain ⟨k,rfl⟩ := h
  rw [pow_mul, powerSum_factor (x^m) k, map_mul]
  exact mul_le_of_le_one_right zero_le (powerSum_integral P (by rw [map_pow,hu,one_pow]) k)

private theorem contact_mod_le (P : Place K) {x : K} (hu : P.valuation K x = 1)
    (m n : ℕ) : P.valuation K (1-x^(n%m)) ≤
      max (P.valuation K (1-x^m)) (P.valuation K (1-x^n)) := by
  let v := P.valuation K
  have he : 1-x^(n%m) = (1-x^n) + -(x^(n%m) * (1-x^(m*(n/m)))) := by
    rw [mul_sub,mul_one,← pow_add,Nat.mod_add_div]
    ring
  rw [he]
  apply v.map_add_le (le_max_right _ _)
  rw [Valuation.map_neg,map_mul,map_pow,hu,one_pow,one_mul]
  exact (contact_dvd_le P hu (dvd_mul_right m (n/m))).trans (le_max_left _ _)

theorem contact_gcd (P : Place K) {x : K} (hu : P.valuation K x = 1) (m n : ℕ) :
    P.valuation K (1-x^(m.gcd n)) =
      max (P.valuation K (1-x^m)) (P.valuation K (1-x^n)) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n _ ih =>
    apply le_antisymm
    · rw [Nat.gcd_rec,ih]
      exact max_le (contact_mod_le P hu m n) (le_max_left _ _)
    · exact max_le (contact_dvd_le P hu (Nat.gcd_dvd_left m n))
        (contact_dvd_le P hu (Nat.gcd_dvd_right m n))

theorem power_contact_coprime (P : Place K) {x : K} (hu : P.valuation K x = 1)
    (ht : P.valuation K (1-x) = 1) {m n : ℕ} (hc : m.Coprime n) :
    P.valuation K (1-x^m) = 1 ∨ P.valuation K (1-x^n) = 1 := by
  have h := contact_gcd P hu m n
  rw [hc.gcd_eq_one,pow_one,ht] at h
  rcases le_total (P.valuation K (1-x^m)) (P.valuation K (1-x^n)) with he|he
  · exact Or.inr ((max_eq_right he).symm.trans h.symm)
  · exact Or.inl ((max_eq_left he).symm.trans h.symm)

end FormalDerivative.Szpiro.FieldProfile.Line
