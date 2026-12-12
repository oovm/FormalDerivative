import FormalDerivativeSzpiro.SlackLower
import FormalDerivativeSzpiro.BalancedSlack

/-! A necessary price for every selection of a nonzero balanced derivative. -/
namespace FormalDerivative.Szpiro.Endpoint

theorem all_gaps_slack_lower {d : ℝ} (hd : 0 < d) (hd' : 6*d ≤ 1) :
    ∃ T : PrimitiveDifference, 2 < T.C.natAbs ∧ Nonempty T.Parts ∧
      (∃ z : ℤ, T.HasGap z ∧ 0 < z) ∧
      ∀ (P : T.Parts) (t : ℝ), t ≤ d → ∀ z : ℤ, T.HasGap z → z ≠ 0 →
        (1+t)*Real.log P.budget + (6*Real.log (1/(6*d)) - loss) <
          Real.log (absRad T.C) + Real.log z.natAbs := by
  obtain ⟨T,u,v,ha,hb,hc,h⟩ := triple_slack_lower (by positivity) hd'
  obtain ⟨w,hw,hpos,_⟩ := T.gap_nonzero hc
  refine ⟨T,hc,T.parts_exist,⟨w,hw,hpos⟩,?_⟩
  intro P t ht z hz hn
  have he := h (6*t) (by linarith)
  have hbgt : Real.log P.budget = 6*Real.log (absRad T.C) := by
    have eq := P.excess_six
    rw [T.pure_excess ha hb] at eq
    linarith
  rw [T.pure_excess ha hb] at he
  rw [hbgt]
  linarith [T.gap_log_lower hz hn]

/-- The lower bound is on the multiplicative constant itself. -/
theorem curve_constant_lower {ε K : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hK : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Real.exp (totalExcess (6+ε) E) ≤ K) :
    Real.exp (-(loss + ∑ᶠ p, exceptionalCost 7 p)) * (1/ε)^6 < K := by
  obtain ⟨E,hE,h⟩ := curve_slack_lower he he1
  apply lt_of_lt_of_le _ (hK E)
  have heq : Real.exp (6*Real.log (1/ε)) = (1/ε)^6 := by
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,← Real.log_pow,Real.exp_log (by positivity)]
  rw [← heq,← Real.exp_add,Real.exp_lt_exp]
  linarith [h ε he.le le_rfl]

end FormalDerivative.Szpiro.Endpoint
