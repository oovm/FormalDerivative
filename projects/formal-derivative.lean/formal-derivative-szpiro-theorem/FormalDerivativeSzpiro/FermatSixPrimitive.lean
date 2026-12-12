import FormalDerivativeSzpiro.FermatSix
import FormalDerivativeSzpiro.FactorBudget

/-! The two Mordell classes on one primitive signed difference. -/
namespace FormalDerivative.Szpiro.FermatSix

variable (T : PrimitiveDifference)

def invariant : ℤ := T.A^2*T.B^3*T.C

theorem invariant_ne : invariant T ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ T.ha) (pow_ne_zero _ T.hb)) T.hc

theorem normalized {t : ℚ} (ht : t ≠ 0) :
    (((T.A:ℚ)*T.B)/t^2)^3 - (((T.A:ℚ)*T.B^2)/t^3)^2 = (invariant T:ℚ)/t^6 := by
  rw [invariant,← T.rel]
  push_cast
  field_simp

/-- The negative class is impossible because both original entries are nonzero. -/
theorem no_negative (t : ℚ) : (invariant T : ℚ) ≠ -16*t^6 := by
  intro h
  have ht : t ≠ 0 := by
    intro he
    exact (by exact_mod_cast invariant_ne T : (invariant T:ℚ) ≠ 0) (by simp [h,he])
  have hn := normalized T ht
  rw [h,mul_div_cancel_right₀ _ (pow_ne_zero 6 ht)] at hn
  exact (div_ne_zero (mul_ne_zero (by exact_mod_cast T.ha : (T.A:ℚ) ≠ 0)
    (by exact_mod_cast T.hb : (T.B:ℚ) ≠ 0)) (pow_ne_zero 2 ht)) (negative hn)

/-- In the positive class there are exactly the two common signs of (4,3,1). -/
theorem positive_iff : (∃ t : ℚ, (invariant T : ℚ) = 432*t^6) ↔
    T.A = 4*T.C ∧ T.B = 3*T.C ∧ T.C.natAbs = 1 := by
  constructor
  · rintro ⟨t,h⟩
    have ht : t ≠ 0 := by
      intro he
      exact (by exact_mod_cast invariant_ne T : (invariant T:ℚ) ≠ 0) (by simp [h,he])
    have hn := normalized T ht
    rw [h,mul_div_cancel_right₀ _ (pow_ne_zero 6 ht)] at hn
    have hp := positive hn
    rw [div_pow,← pow_mul,show (2:ℕ)*3 = 6 by decide,div_eq_iff (by positivity)] at hp
    have he : (T.A*T.B)^3 = 4*invariant T := by
      have eq : ((T.A:ℚ)*T.B)^3 = 4*(invariant T:ℚ) := by
        rw [h]
        linear_combination hp
      exact_mod_cast eq
    have ha : T.A = 4*T.C := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 T.ha) (pow_ne_zero 3 T.hb))
      unfold invariant at he
      linear_combination he
    have hb : T.B = 3*T.C := by have := T.rel; omega
    obtain ⟨a,b,hcop⟩ := T.cop
    have hd : T.C ∣ 1 := ⟨4*a+3*b,by rw [ha,hb] at hcop; linear_combination -hcop⟩
    exact ⟨ha,hb,Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hd)⟩
  · rintro ⟨ha,hb,_⟩
    refine ⟨T.C,?_⟩
    rw [invariant,ha,hb]
    push_cast
    ring

end FormalDerivative.Szpiro.FermatSix
