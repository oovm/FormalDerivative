import FormalDerivativeSzpiro.MarkedMean

/-! Exact loss for the two frames (1,z) and (1,1-z), with z = -t.
The larger local loss is taken before summing over places. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

noncomputable def frameLoss (t : K) (v : AbsoluteValue K ℝ) : ℝ :=
  peak t v + max (peak t v - Real.log (v (-t)))
    (peak t v - Real.log (v (1 - -t)))

private theorem max_loss (m a b : ℝ) :
    m + max (m-a) (m-b) = (m+m) + (max 0 (b-a) - b) := by
  rcases le_total a b with h|h
  · rw [max_eq_left (by linarith : m-b ≤ m-a),max_eq_right (by linarith : 0 ≤ b-a)]
    ring
  · rw [max_eq_right (by linarith : m-a ≤ m-b),max_eq_left (by linarith : b-a ≤ 0)]
    ring

theorem frame_loss_eq {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (v : AbsoluteValue K ℝ) :
    frameLoss t v = (peak t v + peak t v) +
      (Real.posLog (v (rotate t)) - Real.log (v (t+1))) := by
  rw [frameLoss,sub_neg_eq_add,add_comm (1:K) t,map_neg_eq_map,
    rotate,map_div₀,map_neg_eq_map,Real.posLog,Real.log_div (v.pos hs).ne' (v.pos ht).ne']
  exact max_loss _ _ _

variable [NumberField K]

theorem frame_loss_sum {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    placeSum (frameLoss t) = 2 * logHeight (affine t) + logHeight₁ (rotate t) := by
  have hp := peak_terms ht
  have hu := positive_terms (rotate_regular ht hs).1
  have hb := principal_terms hs
  have hd : finiteTerms (fun v => peak t v + peak t v) :=
    Function.HasFiniteSupport.add hp hp
  have hr : finiteTerms (fun v => Real.posLog (v (rotate t)) - Real.log (v (t+1))) :=
    Function.HasFiniteSupport.sub hu hb
  rw [funext (frame_loss_eq ht hs),sum_add hd hr,sum_add hp hp,sum_sub hu hb,
    sum_peak ht,sum_positive,sum_principal hs,sub_zero,two_mul]

theorem frame_loss_window {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) :
    3 * logHeight (affine t) - archError K ≤ placeSum (frameLoss t) ∧
      placeSum (frameLoss t) ≤ 3 * logHeight (affine t) := by
  rw [frame_loss_sum ht hs]
  obtain ⟨hl,hu⟩ := rotate_pair_height ht hs
  constructor <;> linarith

end FormalDerivative.Szpiro.FieldProfile.Line
