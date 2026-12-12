import FormalDerivativeSzpiro.QuinticExcess

/-! Only the simultaneous bounds at all slopes above six allow the
exponent contribution to be removed without changing the threshold. -/
namespace FormalDerivative.Szpiro.FreyPowers

def SixthThreshold : Prop :=
  ∀ d : ℝ, 0 < d → ∃ B : ℝ, ∀ n : ℕ, 0 < n →
    6 * Real.log (baseLoss n) ≤ (1+d) * Real.log (value n) + B

theorem sixthThreshold_of_quintic (h : ∀ L : ℝ, 6 < L → QuinticBound L) :
    SixthThreshold := by
  intro d hd
  have hl : 6 < 6+d := by linarith
  obtain ⟨B,hB⟩ := (quintic_iff_excess hl.le).mp (h _ hl)
  refine ⟨B,?_⟩
  intro n hn
  have hi : 0 ≤ Real.log (exponentPart n) :=
    Real.log_nonneg (by exact_mod_cast (exponentPart_pos n : 1 ≤ exponentPart n))
  have hw : 0 ≤ Real.log (baseLoss n) :=
    Real.log_nonneg (by exact_mod_cast (baseLoss_pos n : 1 ≤ baseLoss n))
  have hx := hB n hn
  rw [quintic_split hn] at hx
  linarith [mul_nonneg hd.le hi, mul_nonneg hd.le hw]

theorem quintic_of_sixthThreshold (h : SixthThreshold) (L : ℝ) (hL : 6 < L) :
    QuinticBound L := by
  have h0 : 0 < L := by linarith
  let d := 5*(L-6)/(7*L)
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  have he : 7*L*d = 5*(L-6) := mul_div_cancel₀ _ (by positivity : 7*L ≠ 0)
  obtain ⟨B,hB⟩ := h d hd
  apply (quintic_iff_excess hL.le).mpr
  refine ⟨L*(B/6-Real.log (d*Real.log 5)-1),?_⟩
  intro n hn
  rw [quintic_split hn]
  linarith [mul_le_mul_of_nonneg_left (hB n hn) h0.le,
    mul_le_mul_of_nonneg_left (exponent_log_bound hd hn) h0.le,
    congrArg (fun t : ℝ => t * Real.log (value n)) he]

theorem quintic_iff_sixthThreshold :
    (∀ L : ℝ, 6 < L → QuinticBound L) ↔ SixthThreshold :=
  ⟨sixthThreshold_of_quintic, quintic_of_sixthThreshold⟩

theorem sixthThreshold_of_rational
    (h : ∀ L : ℝ, 6 < L → ∃ K : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      totalExcess L E ≤ K) : SixthThreshold := by
  apply sixthThreshold_of_quintic
  intro L hL
  obtain ⟨K,hK⟩ := h L hL
  exact ⟨K,fun _ _ _ _ E _ _ => hK E⟩

end FormalDerivative.Szpiro.FreyPowers
