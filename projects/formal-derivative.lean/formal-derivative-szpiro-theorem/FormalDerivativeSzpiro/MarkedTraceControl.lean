import FormalDerivativeSzpiro.MarkedTracePower

/-! The two necessary inequalities alone cannot exclude an exceptional sequence. An ordinary sequence of rational powers satisfies both at arbitrarily large height. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

theorem trace_crowding_control {δ : ℝ} (hd : 0 ≤ δ) (hu : δ < 1) (C M : ℝ) :
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ a^2-b^2 = 1 ∧ M < logHeight (affine (b^2)) ∧
      let x := a+b
      let y := (a+1)/b
      let L := δ/4 * logHeight (affine (b^2)) + C
      (x-1)*y = x+1 ∧ L < tracePairMass x + tracePairMass y ∧
      L < traceMinorMass x + traceMinorMass y + repeatMass (b/a) + coverCost ℚ / 2 := by
  let D := 2 * traceCost ℚ + archError ℚ
  let R := max (chartRad (2:ℚ)) (chartRad (2:ℚ)⁻¹)
  let E := |coverCost ℚ / 2|
  obtain ⟨x,hx,hh,hr,hi⟩ := trace_power_large
    (max ((M+coverCost ℚ)/4) ((δ/4*D+C+R+E)/(1-δ)))
  obtain ⟨hm,hl⟩ := max_lt_iff.mp hh
  have hv := (div_lt_iff₀ (sub_pos.mpr hu)).mp hl
  obtain ⟨a,b,ha,hb,he,hs,hH⟩ := trace_power_frame hx
  have ha' : a^2 = b^2+1 := by linear_combination he
  have hupper := (trace_heights (pow_ne_zero 2 hb) (show b^2+1 ≠ 0 by rw [← ha']; exact pow_ne_zero 2 ha)
    ha' (rfl : b^2 = b^2)).2.2.2.1
  rw [hs] at hupper
  have hlarge : M < logHeight (affine (b^2)) := by linarith only [hm,hupper]
  have hc := mul_le_mul_of_nonneg_left hH (show 0 ≤ δ/4 by positivity)
  have hgap : δ/4 * logHeight (affine (b^2)) + C + E < logHeight₁ x - R := by
    unfold D at hv
    linarith only [hv,hc]
  have hx0 := (zero_lt_one.trans hx).ne'
  have hminor : logHeight₁ x - R ≤ traceMinorMass x := by
    rw [traceMinorMass,repeat_eq hx0,repeat_eq (inv_ne_zero hx0),logHeight₁_inv,hr,hi]
    exact le_min (sub_le_sub_left (le_max_left _ _) _) (sub_le_sub_left (le_max_right _ _) _)
  have hpair : traceMinorMass x ≤ tracePairMass x :=
    (min_le_left _ _).trans (le_add_of_nonneg_right (repeat_nonneg x⁻¹))
  have hpos (y : ℚ) : 0 ≤ tracePairMass y := add_nonneg (repeat_nonneg _) (repeat_nonneg _)
  have hmin (y : ℚ) : 0 ≤ traceMinorMass y := le_min (repeat_nonneg _) (repeat_nonneg _)
  refine ⟨a,b,ha,hb,he,hlarge,(trace_pair ha hb he).2.2.2.2.1,?_⟩
  rw [hs]
  constructor
  · have hE : 0 ≤ E := abs_nonneg _
    linarith only [hgap,hminor,hpair,hpos ((a+1)/b),hE]
  · have hE : -(coverCost ℚ / 2) ≤ E := neg_le_abs _
    linarith only [hgap,hminor,hmin ((a+1)/b),repeat_nonneg (b/a),hE]

end FormalDerivative.Szpiro.FieldProfile.Line
