import FormalDerivativeSzpiro.IntegralLift
import FormalDerivativeSzpiro.PlaceModels

/-! A single rational curve with prescribed minimal orders at every prime away from 6. -/
namespace FormalDerivative.Szpiro

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve
open scoped WithZero

def rationalPlace {p : ℕ} (hp : p.Prime) : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp), Ideal.span_singleton_eq_bot.not.mpr
      (Int.natCast_ne_zero.mpr hp.ne_zero)⟩

def intOrder (p : ℕ) (x : ℤ) : ℤ := x.natAbs.factorization p

theorem rational_valuation_int {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    (rationalPlace hp).valuation ℚ (x : ℚ) = WithZero.exp (-intOrder p x) := by
  let P := rationalPlace hp
  have h (k : ℕ) : P.intValuation x ≤ WithZero.exp (-(k : ℤ)) ↔
      k ≤ x.natAbs.factorization p := by
    rw [intValuation_le_pow_iff_mem]
    change x ∈ (Ideal.span {(p : ℤ)})^k ↔ _
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← Nat.cast_pow, Int.natCast_dvd,
      hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)]
  change P.valuation ℚ (algebraMap ℤ ℚ x) = _
  rw [valuation_of_algebraMap, P.intValuation_eq_exp_neg_multiplicity hx]
  simp only [P.intValuation_eq_exp_neg_multiplicity hx, WithZero.exp_le_exp,
    neg_le_neg_iff, Nat.cast_le] at h
  have he : multiplicity P.asIdeal (Ideal.span {x}) = x.natAbs.factorization p :=
    le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
  rw [he]
  rfl

theorem rational_twelve_unit {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (rationalPlace hp).valuation ℚ 12 = 1 := by
  have h : ¬ p ∣ 12 := by
    intro h
    have hm := Nat.le_of_dvd (by decide : 0 < 12) h
    interval_cases p <;> norm_num at *
  have he := rational_valuation_int hp (show (12 : ℤ) ≠ 0 by decide)
  simpa [intOrder, Nat.factorization_eq_zero_of_not_dvd h] using he

theorem primitive_integer_orders {p : ℕ} (hp : p.Prime) {A B C : ℤ}
    (hAB : IsCoprime A B) (h : A - B = C) :
    primitiveOrders (intOrder p A) (intOrder p B) (intOrder p C) := by
  have h0 (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) : intOrder p x = 0 := by
    simp [intOrder, Nat.factorization_eq_zero_of_not_dvd (Int.natCast_dvd.not.mp hx)]
  have hab (ha : (p : ℤ) ∣ A) (hb : (p : ℤ) ∣ B) : False :=
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (hAB.isUnit_of_dvd' ha hb)
  refine ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, ?_⟩
  by_cases ha : (p : ℤ) ∣ A
  · have hc : ¬ (p : ℤ) ∣ C := fun hc => hab ha (by
      simpa [← h] using dvd_sub ha hc)
    simp [h0 B (hab ha), h0 C hc]
  by_cases hb : (p : ℤ) ∣ B
  · have hc : ¬ (p : ℤ) ∣ C := fun hc => ha (by
      simpa [← h] using dvd_add hc hb)
    simp [h0 A ha, h0 C hc]
  simp [h0 A ha, h0 B hb]

private theorem ord_mul (p : ℕ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    intOrder p (x*y) = intOrder p x + intOrder p y := by
  simp only [intOrder, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hx)
    (Int.natAbs_ne_zero.mpr hy), Finsupp.add_apply, Nat.cast_add]

private theorem ord_pow (p : ℕ) (x : ℤ) (n : ℕ) :
    intOrder p (x^n) = n * intOrder p x := by
  simp [intOrder, Int.natAbs_pow, Nat.factorization_pow]

private theorem lift_realizes {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {A B C U V M : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hAB : IsCoprime A B) (h : A - B = C) (hm : M ≠ 0)
    (hu : U^3 = A*M) (hv : V^2 = B*M) (hw : U^3 - V^2 = C*M)
    (hf : intOrder p (C*M) = intOrder p C + profileShift (intOrder p A) (intOrder p B)) :
    RealizedAt (rationalPlace hp) (mordellModel (U : ℚ) V)
      (intOrder p C + profileShift (intOrder p A) (intOrder p B))
      (profileCharge (intOrder p A) (intOrder p B) (intOrder p C)) := by
  have hu0 : U ≠ 0 := fun he => mul_ne_zero ha hm (hu.symm.trans (by simp [he]))
  have hv0 : V ≠ 0 := fun he => mul_ne_zero hb hm (hv.symm.trans (by simp [he]))
  have hh := minimal_at_place_of_unit (rationalPlace hp) (rational_twelve_unit hp h5)
    (u := (U : ℚ)) (v := (V : ℚ)) (w := ((C*M : ℤ) : ℚ))
    (by exact_mod_cast hu0) (by exact_mod_cast hv0) (by exact_mod_cast mul_ne_zero hc hm)
    (by exact_mod_cast hw)
  dsimp only at hh
  rw [rational_valuation_int hp hu0, rational_valuation_int hp hv0,
    rational_valuation_int hp (mul_ne_zero hc hm)] at hh
  simp only [WithZero.log_exp, neg_neg] at hh
  obtain ⟨h0, h12, _, _, hmin, hcharge⟩ :=
    profile_attained _ _ _ (primitive_integer_orders hp hAB h)
  have hM : intOrder p M = profileShift (intOrder p A) (intOrder p B) := by
    rw [ord_mul p hc hm] at hf
    exact add_left_cancel hf
  have eU : 3 * intOrder p U = intOrder p A + intOrder p M := by
    simpa only [ord_pow, Nat.cast_ofNat, ord_mul p ha hm] using congrArg (intOrder p) hu
  have eV : 2 * intOrder p V = intOrder p B + intOrder p M := by
    simpa only [ord_pow, Nat.cast_ofNat, ord_mul p hb hm] using congrArg (intOrder p) hv
  have hq : profileShift (intOrder p A) (intOrder p B) / 12 = 0 := by omega
  rw [eU, eV, hM, hmin, hq, mul_zero, sub_zero, sub_zero, hf, hcharge] at hh
  exact hh

/-- The existential precedes the universal prime quantifier. Neither the
curve nor its j-invariant may depend on the chosen place. -/
theorem simultaneous_minimal_lift {A B C : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hAB : IsCoprime A B) (h : A - B = C) :
    ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic), E.j / 1728 = (A : ℚ) / C ∧
      ∀ (p : ℕ) (hp : p.Prime), 5 ≤ p →
        RealizedAt (rationalPlace hp) E
          (intOrder p C + profileShift (intOrder p A) (intOrder p B))
          (profileCharge (intOrder p A) (intOrder p B) (intOrder p C)) := by
  obtain ⟨U,V,M,hm,hu,hv,hw,_,_,hf⟩ := simultaneous_lift ha hb hc h
  let E := mordellModel (U : ℚ) V
  have he : E.Δ = 12^3 * ((C : ℚ) * M) := by
    rw [mordellModel_discriminant]
    exact congrArg (fun x : ℚ => 12^3 * x) (by exact_mod_cast hw)
  have hC : (C : ℚ) ≠ 0 := by exact_mod_cast hc
  have hM : (M : ℚ) ≠ 0 := by exact_mod_cast hm
  have hE : E.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, he]
    positivity
  refine ⟨E, hE, ?_, fun p hp h5 => lift_realizes hp h5 ha hb hc hAB h hm hu hv hw (hf p)⟩
  have hU : (U : ℚ)^3 = (A : ℚ)*M := by exact_mod_cast hu
  rw [j_eq, he, mordellModel_c₄, mul_pow, hU]
  field_simp
  ring

end FormalDerivative.Szpiro
