import FormalDerivativeSzpiro.FieldCastDescent
import FormalDerivativeSzpiro.SlackLower

/-! Degree dependence for the unnormalized absolute ideal norm. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField
open scoped Classical

theorem field_slack_lower (K : Type*) [Field K] [NumberField K] :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic), ∀ η : ℝ, 0 ≤ η → η ≤ ε →
        (Module.finrank ℚ K : ℝ) * (6*Real.log (1/ε)) - B < curveSum (6+η) E := by
  obtain ⟨S,_,hall⟩ := simultaneous K
  refine ⟨(Module.finrank ℚ K : ℝ)*Endpoint.loss + errorSum 7 S,?_⟩
  intro ε he he1
  obtain ⟨T,_,_,_,_,_,ht⟩ := Endpoint.triple_slack_lower he he1
  obtain ⟨hz,hz'⟩ := cast_ne K T
  obtain ⟨E,hE,hj,hop⟩ := hall _ hz hz'
  refine ⟨E,hE,?_⟩
  intro η hη hη'
  have hL : 6 ≤ 6+η := by linarith
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hl := (mul_lt_mul_of_pos_left (ht η hη') hd).trans_le
    ((cast_profile K T hL).trans (profile_le S hz hz' E hj hop hL))
  have hb : errorSum (6+η) S ≤ errorSum 7 S := by
    rw [errorSum_eq,errorSum_eq]
    apply Finset.sum_le_sum
    intro P _
    exact mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg P)
  linarith

theorem field_constant_lower (K : Type*) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ C : ℝ, 0 < C →
      (∀ (E : WeierstrassCurve K) [E.IsElliptic],
        (Ideal.absNorm (discIdeal E) : ℝ) ≤ C * (Ideal.absNorm (tameIdeal E) : ℝ)^(6+ε)) →
      c * (1/ε)^(6 * Module.finrank ℚ K) < C := by
  obtain ⟨B,h⟩ := field_slack_lower K
  refine ⟨Real.exp (-B),Real.exp_pos _,?_⟩
  intro ε he he1 C hC hb
  obtain ⟨E,hE,hl⟩ := h ε he he1
  have ht := (hl ε he.le le_rfl).trans_le ((curveSum_le_iff (6+ε) E hC).mpr (hb E))
  rw [← Real.log_lt_log_iff (by positivity) hC,Real.log_mul (Real.exp_pos _).ne'
    (by positivity),Real.log_exp,Real.log_pow]
  push_cast
  linarith

end FormalDerivative.Szpiro.FieldProfile
