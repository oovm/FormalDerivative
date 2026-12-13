import FormalDerivativeSzpiro.MarkedTraceHeight

/-! A violating frame forces excess both outside the unsplit coordinate and after dropping the larger orientation of each trace. The two inequalities use the same roots. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def tracePairMass (x : K) : ℝ := repeatMass x + repeatMass x⁻¹
noncomputable def traceMinorMass (x : K) : ℝ := min (repeatMass x) (repeatMass x⁻¹)

theorem trace_crowding {a b t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (ha : a^2 = t+1) (hb : b^2 = t) {L : ℝ}
    (hover : 2 * logHeight (affine t) + L + 2 * traceCost K <
      ∑ i, repeatMass (chart t i)) :
    let x := a+b
    let y := (a+1)/b
    L < tracePairMass x + tracePairMass y ∧
    L < traceMinorMass x + traceMinorMass y + repeatMass (b/a) + coverCost K / 2 := by
  have ha0 : a ≠ 0 := fun h => hs (by rw [← ha,h]; simp)
  have hb0 : b ≠ 0 := fun h => ht (by rw [← hb,h]; simp)
  obtain ⟨hx,hy,tx,ty,_,_,_⟩ := trace_pair ha0 hb0 (by rw [ha,hb]; ring)
  obtain ⟨h0,h1,h2,h3,h4⟩ := trace_heights ht hs ha hb
  have htx := trace_repeat_lower hx ha0 (Or.inl rfl) tx
  have hty := trace_repeat_lower hy (inv_ne_zero hb0) (Or.inr rfl) ty
  have hc0 : chart t 0 = a^2 := ha.symm
  have hc1 : chart t 1 = (b⁻¹)^2 := by rw [inv_pow,hb]; rfl
  have hc2 : chart t 2 = (b/a)^2 := by rw [div_pow,ha,hb]; rfl
  rw [Fin.sum_univ_three,hc0,hc1,hc2,repeat_square_exact ha0,
    repeat_square_exact (inv_ne_zero hb0),repeat_square_exact (div_ne_zero hb0 ha0)] at hover
  have hsum : logHeight (affine t)/2 + L <
      tracePairMass (a+b) + tracePairMass ((a+1)/b) + repeatMass (b/a) := by
    unfold tracePairMass
    linarith only [h0,h1,h2,hover,htx,hty]
  have haux (z : K) (hz : z ≠ 0) : tracePairMass z ≤ traceMinorMass z + logHeight₁ z := by
    unfold tracePairMass traceMinorMass
    rw [← min_add_max (repeatMass z) (repeatMass z⁻¹)]
    exact add_le_add_right (trace_orientation hz) _
  constructor
  · have hu := (le_max_left _ _).trans (trace_orientation (div_ne_zero hb0 ha0))
    linarith only [hsum,hu,h2]
  · linarith only [hsum,haux _ hx,haux _ hy,h3,h4]

theorem trace_crowding_failure {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hf : ¬ SwitchBound K δ) (C : ℝ) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a^2-b^2 = 1 ∧
      let x := a+b
      let y := (a+1)/b
      let L := δ/4 * logHeight (affine (b^2)) + C
      (x-1)*y = x+1 ∧ L < tracePairMass x + tracePairMass y ∧
      L < traceMinorMass x + traceMinorMass y + repeatMass (b/a) + coverCost K / 2 := by
  obtain ⟨t,ht,hs,hq,h⟩ := squareBudget_failure hd hu hf (C + 2 * traceCost K)
  obtain ⟨a,ha⟩ := hq 0
  obtain ⟨z,hz⟩ := hq 1
  change t+1 = a^2 at ha
  change t⁻¹ = z^2 at hz
  let b := z⁻¹
  have hb : b^2 = t := by rw [show b = z⁻¹ from rfl,inv_pow,← hz,inv_inv]
  have ha0 : a ≠ 0 := fun he => hs (by rw [ha,he]; simp)
  have hb0 : b ≠ 0 := fun he => ht (by rw [← hb,he]; simp)
  have he : a^2-b^2 = 1 := by rw [← ha,hb]; ring
  refine ⟨a,b,ha0,hb0,he,(trace_pair ha0 hb0 he).2.2.2.2.1,?_⟩
  apply trace_crowding ht hs ha.symm hb
  rw [hb]
  linarith only [h]

end FormalDerivative.Szpiro.FieldProfile.Line
