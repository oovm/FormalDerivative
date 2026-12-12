import FormalDerivativeSzpiro.MarkedForms

/-! Passing from the two linear frames to one marked line costs a
field-dependent additive constant but no part of the height slope. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]
open scoped Polynomial

noncomputable def frameExcess (δ : ℝ) (z : K) : ℝ :=
  placeSum (frameLoss (-z)) - (2+δ) * logHeight (affine (-z))

theorem frame_excess_window {z : K} (hz : z ≠ 0) (hz' : z ≠ 1)
    {δ : ℝ} (hd : δ ≤ 1) :
    (1-δ) * logHeight₁ z - archError K ≤ frameExcess δ z ∧
      frameExcess δ z ≤ (1-δ) * logHeight₁ z + (1-δ) * archError K := by
  have ht := neg_ne_zero.mpr hz
  have hs : -z+1 ≠ 0 := by
    rw [add_comm,← sub_eq_add_neg]
    exact sub_ne_zero.mpr hz'.symm
  have hl := parameter_le ht hs
  rw [logHeight₁_neg,← logHeight_smul_eq_logHeight (jac (-z))
    (mul_ne_zero ht hs),← scale_jac ht hs] at hl
  have hu := affine_height ht
  rw [logHeight₁_neg] at hu
  obtain ⟨hf,hg⟩ := frame_loss_window ht hs
  have hlo := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd)
  have hup := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd)
  unfold frameExcess
  constructor
  · linarith only [hf,hlo]
  · linarith only [hg,hup]

/-- Keep the same exceptional equation on the normalized line in both
directions. This statement does not assume a choice of projective lift. -/
theorem frame_iff_joint_at {δ : ℝ} (hd : δ ≤ 1) (p : K[X]) :
    (∃ B : ℝ, ∀ z : K, p.eval z ≠ 0 → z ≠ 0 → z ≠ 1 →
      frameExcess δ z ≤ joint z + B) ↔
    (∃ C : ℝ, ∀ z : K, p.eval z ≠ 0 → z ≠ 0 → z ≠ 1 →
      (1-δ) * logHeight₁ z ≤ joint z + C) := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨B + archError K,fun z hp hz hz' => ?_⟩
    linarith only [(frame_excess_window hz hz' hd).1,h z hp hz hz']
  · rintro ⟨C,h⟩
    refine ⟨C + (1-δ)*archError K,fun z hp hz hz' => ?_⟩
    linarith only [(frame_excess_window hz hz' hd).2,h z hp hz hz']

def FramesOutside (K : Type*) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∃ p : K[X], p ≠ 0 ∧ ∃ B : ℝ, ∀ z : K, p.eval z ≠ 0 → z ≠ 0 → z ≠ 1 →
    frameExcess δ z ≤ joint z + B

theorem frames_iff_joint {δ : ℝ} (hd : δ ≤ 1) :
    FramesOutside K δ ↔ JointOutside K δ :=
  exists_congr fun p => and_congr_right fun _ => frame_iff_joint_at hd p

theorem curves_of_frames (h : ∀ δ : ℝ, 0 < δ → δ < 1 → FramesOutside K δ) :
    ∀ L : ℝ, 6 < L → CurveBound K L :=
  curves_of_joint fun δ hδ hd => (frames_iff_joint hd.le).mp (h δ hδ hd)

end FormalDerivative.Szpiro.FieldProfile.Line
