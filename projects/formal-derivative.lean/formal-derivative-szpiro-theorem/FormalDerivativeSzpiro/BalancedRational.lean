import FormalDerivativeSzpiro.BalancedSlack
import FormalDerivativeSzpiro.SpecialFibre

/-! All rational curves, not only the power family. The small-gap
condition uses only the arithmetic budget of a primitive difference. -/
namespace FormalDerivative.Szpiro

def SmallGaps : Prop :=
  ∀ d : ℝ, 0 < d → ∃ B : ℝ, ∀ T : PrimitiveDifference, 2 < T.C.natAbs →
    ∀ P : T.Parts, ∃ z : ℤ, T.HasGap z ∧ z ≠ 0 ∧
      Real.log (absRad T.C) + Real.log z.natAbs ≤ (1+d)*Real.log P.budget + B

theorem smallGaps_of_rational
    (h : ∀ L : ℝ, 6 < L → ∃ K : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      totalExcess L E ≤ K) : SmallGaps := by
  intro d hd
  have hl : 6 < 6+d/2 := by linarith
  obtain ⟨K,hK⟩ := (rational_tame_iff_integer _ hl.le).mp (h _ hl)
  let δ := d/(2+d)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ*(2+d) = d := div_mul_cancel₀ _ (by positivity : 2+d ≠ 0)
  obtain ⟨B,hB⟩ := PrimitiveDifference.gap_window hδ
  refine ⟨(1+δ)*K+B,?_⟩
  intro T hc P
  obtain ⟨z,hz,hp,_,hup⟩ := hB T hc
  refine ⟨z,hz,hp.ne',hup.trans ?_⟩
  have hb := (P.slope_window (half_pos hd).le).2.trans (hK T)
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+δ),
    congrArg (fun t : ℝ => t*Real.log P.budget) he]

theorem rational_of_smallGaps (h : SmallGaps) (L : ℝ) (hL : 6 < L) :
    ∃ K : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], totalExcess L E ≤ K := by
  let d := (L-6)/6
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨B,hB⟩ := h d hd
  apply (rational_tame_iff_integer L hL.le).mpr
  refine ⟨max B (Real.log 2),?_⟩
  intro T
  obtain ⟨P⟩ := T.parts_exist
  by_cases hc : 2 < T.C.natAbs
  · obtain ⟨z,hz,h0,hup⟩ := hB T hc P
    have hlow := T.gap_log_lower hz h0
    have hs := (P.slope_window hd.le).1
    rw [show 6+6*d = L by unfold d; ring] at hs
    exact le_trans (show T.excess L ≤ B by linarith) (le_max_left _ _)
  · have hx : Real.log T.C.natAbs ≤ Real.log 2 :=
      Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr T.hc)
        (by exact_mod_cast le_of_not_gt hc)
    have hq : 0 ≤ Real.log P.budget := Real.log_nonneg (by exact_mod_cast P.budget_pos)
    apply le_trans (T.excess_antitone hL.le)
    rw [P.excess_six]
    exact (sub_le_self _ hq).trans (hx.trans (le_max_right _ _))

theorem rational_tame_iff_smallGaps :
    (∀ L : ℝ, 6 < L → ∃ K : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      totalExcess L E ≤ K) ↔ SmallGaps :=
  ⟨smallGaps_of_rational,rational_of_smallGaps⟩

end FormalDerivative.Szpiro
