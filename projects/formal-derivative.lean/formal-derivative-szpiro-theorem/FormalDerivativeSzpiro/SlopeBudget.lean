import FormalDerivativeSzpiro.SlopeTransfer
import FormalDerivativeSzpiro.BalancedSlack

/-! The transfer in signed primitive coordinates, with the original
sixfold budget. No hypothesis on the number of prime factors. -/
namespace FormalDerivative.Szpiro.Slope

variable {T : PrimitiveDifference} (P : T.Parts)

def leftCoeff : ℤ := T.A.sign * (P.r : ℤ) * P.s^2
def rightCoeff : ℤ := T.B.sign * (P.t : ℤ)

theorem left_eq : leftCoeff P * P.x^3 = T.A := by
  have h := Int.sign_mul_natAbs T.A
  rw [P.left] at h
  push_cast at h
  unfold leftCoeff
  linear_combination h

theorem right_eq : rightCoeff P * P.y^2 = T.B := by
  have h := Int.sign_mul_natAbs T.B
  rw [P.right] at h
  push_cast at h
  unfold rightCoeff
  linear_combination h

theorem coprime {d e : ℤ} (h : T.C = d*e) : IsCoprime d (P.x : ℤ) := by
  have hc : IsCoprime T.C T.A :=
    Int.isCoprime_iff_nat_coprime.mpr T.coprime_entries.2.1.symm
  have hx : (P.x:ℤ) ∣ T.A := by
    rw [← left_eq P]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  exact ((hc.of_isCoprime_of_dvd_right hx).symm.of_isCoprime_of_dvd_right
    (show d ∣ T.C from ⟨e,h⟩)).symm

def cost (m n e : ℤ) : ℕ :=
  e.natAbs * (leftCoeff P * P.x * n^2 - rightCoeff P * m^2).natAbs

/-- The size test concerns the other linear factor, not the determinant. -/
def Admissible (m n d e : ℤ) : Prop :=
  T.C = d*e ∧ d ∣ m*P.x - n*P.y ∧ n ≠ 0 ∧
    (e*n^2).natAbs < (rightCoeff P * (m*P.x+n*P.y)).natAbs

theorem cost_lower {m n d e : ℤ} (h : Admissible P m n d e) :
    T.C.natAbs ≤ cost P m n e := by
  obtain ⟨hc,hs,hn,hsep⟩ := h
  have hne : d*e ≠ 0 := hc ▸ T.hc
  have hr : leftCoeff P * P.x^3 - rightCoeff P * P.y^2 = d*e := by
    rw [left_eq,right_eq,T.rel,hc]
  rw [hc]
  exact transfer hr (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
    (coprime P hc) hs hn hsep

theorem curve_bound {m n d e : ℤ} (h : Admissible P m n d e)
    (hb : cost P m n e ≤ P.budget)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hj : E.j / 1728 = T.z)
    {L : ℝ} (hL : 6 ≤ L) : totalExcess L E ≤ ∑ᶠ p, exceptionalCost L p := by
  have ht := P.six_iff.mpr ((cost_lower P h).trans hb)
  exact (T.curve_le L hL E hj).trans (add_le_of_nonpos_left ((T.excess_antitone hL).trans ht))

theorem gap_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ (U : PrimitiveDifference) (D : U.Parts), 2 < U.C.natAbs →
      ∀ m n d e : ℤ, Admissible D m n d e → cost D m n e ≤ D.budget →
      ∃ z : ℤ, U.HasGap z ∧ 0 < z ∧
        Real.log (absRad U.C) + Real.log z.natAbs ≤ (1+δ)*Real.log D.budget+B := by
  obtain ⟨B,hB⟩ := PrimitiveDifference.gap_window hδ
  refine ⟨B,?_⟩
  intro U D hc m n d e ha hb
  obtain ⟨z,hz,hp,_,hu⟩ := hB U hc
  have hl := Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr U.hc : (0:ℝ) < U.C.natAbs)
    (show (U.C.natAbs:ℝ) ≤ D.budget by exact_mod_cast (cost_lower D ha).trans hb)
  have scaled := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+δ)
  exact ⟨z,hz,hp,hu.trans (by linarith)⟩

end FormalDerivative.Szpiro.Slope
