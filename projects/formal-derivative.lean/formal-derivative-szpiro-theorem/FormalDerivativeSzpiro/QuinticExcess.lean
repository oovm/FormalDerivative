import FormalDerivativeSzpiro.QuinticPowers

/-! The fifth power is visible in the excess of actual rational curves.
All twists in the specified fibres are included in the upper bound. -/
namespace FormalDerivative.Szpiro.FreyPowers
open scoped Classical

noncomputable def quinticExcess (L : ℝ) (n : ℕ) : ℝ :=
  5*Real.log (value n) - L*Real.log (radical n)

theorem quintic_split {n : ℕ} (hn : 0 < n) (L : ℝ) :
    quinticExcess L n =
      L*(Real.log (baseLoss n) + Real.log (exponentPart n)) - (L-5)*Real.log (value n) := by
  have h := loss_eq hn L
  unfold lossExcess at h
  unfold quinticExcess
  linarith

theorem OnQuintic.compare {n : ℕ} {T : PrimitiveDifference} (ht : OnQuintic n T)
    (hn : 0 < n) (L : ℝ) :
    quinticExcess L n - L*Real.log 6 ≤ T.excess L ∧
      T.excess L ≤ quinticExcess L n - L*Real.log 6 + Real.log 216 := by
  obtain ⟨h,h'⟩ := ht.size hn
  have hr := ht.rad_eq hn
  obtain ⟨_,_,ha,hb,_⟩ := ht
  have hv := value_pos hn
  have hR := radical_pos n
  have hC := Int.natAbs_pos.mpr T.hc
  have a : Real.log ((value n : ℝ)^5) ≤ Real.log T.C.natAbs :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  have b : Real.log T.C.natAbs ≤ Real.log (216*(value n : ℝ)^5) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h')
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at b
  rw [Real.log_pow] at a
  norm_num only [Nat.cast_ofNat] at a b
  rw [T.pure_excess ha hb, hr, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity)]
  unfold quinticExcess
  constructor <;> linarith

def QuinticBound (L : ℝ) : Prop :=
  ∃ B : ℝ, ∀ (n : ℕ), 0 < n → ∀ T, OnQuintic n T →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j / 1728 = T.z → totalExcess L E ≤ B

theorem quintic_iff_excess {L : ℝ} (hL : 6 ≤ L) :
    QuinticBound L ↔ ∃ B : ℝ, ∀ n : ℕ, 0 < n → quinticExcess L n ≤ B := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B + (∑ᶠ p, exceptionalCost L p) + L*Real.log 6, ?_⟩
    intro n hn
    obtain ⟨T,ht⟩ := onQuintic_exists hn
    obtain ⟨E,hE,he,hl⟩ := T.lift_le
    exact sub_le_iff_le_add.mp ((ht.compare hn L).1.trans ((hl L hL).trans
      (add_le_add_left (hB n hn T ht E he) _)))
  · rintro ⟨B,hB⟩
    refine ⟨B - L*Real.log 6 + Real.log 216 + ∑ᶠ p, exceptionalCost L p, ?_⟩
    intro n hn T ht E hE he
    apply (T.curve_le L hL E he).trans
    exact add_le_add_left ((ht.compare hn L).2.trans (by linarith [hB n hn])) _

/-- At every fixed slope in [6,10) the bound forces a positive power of
prime factors of multiplicity one, even for the worst individual exponent. -/
theorem quintic_once_lower {L : ℝ} (hL : 6 ≤ L) (h : QuinticBound L) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n →
      (10-L)*Real.log (value n) ≤ L*Real.log (once (value n)) + B := by
  obtain ⟨B,hB⟩ := (quintic_iff_excess hL).mp h
  refine ⟨2*B,?_⟩
  intro n hn
  have hv := value_pos hn
  have ho := once_pos (value n)
  have hR := radical_pos n
  obtain ⟨T,ht⟩ := onQuintic_exists hn
  have hr := ht.rad_eq hn
  obtain ⟨_,_,_,_,hc⟩ := ht
  have hs : ∀ p : ℕ, p.Prime → p ∣ T.C.natAbs → p ∣ 6 ∨ p ∣ value n := by
    intro p hp hd
    rw [hc,hp.dvd_mul,hp.dvd_mul] at hd
    rcases hd with (h|h)|h
    · exact Or.inl (hp.dvd_of_dvd_pow (dvd_trans h (by decide : 108 ∣ 6^3)))
    · exact Or.inl (hp.dvd_of_dvd_pow h)
    · exact Or.inr (hp.dvd_of_dvd_pow h)
  have hd := rad_square hv hs
  rw [hr,mul_pow] at hd
  have hsq := Nat.le_of_dvd (Nat.mul_pos hv ho) (Nat.dvd_of_mul_dvd_mul_left
    (by decide : 0 < 6^2) hd)
  have hx : Real.log ((radical n : ℝ)^2) ≤ Real.log ((value n : ℝ)*once (value n)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hsq)
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity)] at hx
  have hb := hB n hn
  unfold quinticExcess at hb
  linarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ L)]

end FormalDerivative.Szpiro.FreyPowers
