import FormalDerivativeSzpiro.MarkedTraceTransport

/-! A one-parameter criterion. The two first supports are charged before comparing any repeated mass. No extension of the number field is used. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K]

def traceTransform (x : K) : K := (x^2-1)/(x^2+1)

theorem trace_transform_frame [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : a^2-b^2 = 1) :
    let x := a+b
    x ≠ 0 ∧ x^2-1 ≠ 0 ∧ x^2+1 ≠ 0 ∧ traceTransform x = b/a := by
  have hx := (trace_pair ha hb he).1
  have hn : (a+b)^2-1 = 2*b*(a+b) := by linear_combination he
  have hd : (a+b)^2+1 = 2*a*(a+b) := by linear_combination -he
  have h2 : (2:K) ≠ 0 := by norm_num
  dsimp only [traceTransform]
  rw [hn,hd]
  exact ⟨hx,mul_ne_zero (mul_ne_zero h2 hb) hx,mul_ne_zero (mul_ne_zero h2 ha) hx,
    by field_simp⟩

variable [NumberField K]

def TraceBound (K : Type*) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : K, x ≠ 0 → x^2-1 ≠ 0 → x^2+1 ≠ 0 →
    tracePairMass (traceTransform x) ≤ traceSupport x + δ * logHeight₁ x + C

theorem trace_failure {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) (hf : ¬ SwitchBound K δ)
    (C : ℝ) :
    ∃ x : K, x ≠ 0 ∧ x^2-1 ≠ 0 ∧ x^2+1 ≠ 0 ∧
      traceSupport x + δ * logHeight₁ x + C < tracePairMass (traceTransform x) := by
  obtain ⟨t,ht,hs,hq,h⟩ := squareBudget_failure hd hu hf
    (C + archError K + chartRad (2:K)⁻¹ + δ/4 * coverCost K)
  obtain ⟨a,ha⟩ := hq 0
  obtain ⟨z,hz⟩ := hq 1
  change t+1 = a^2 at ha
  change t⁻¹ = z^2 at hz
  let b := z⁻¹
  have hb : b^2 = t := by rw [show b = z⁻¹ from rfl,inv_pow,← hz,inv_inv]
  have ha0 : a ≠ 0 := fun he => hs (by rw [ha,he]; simp)
  have hb0 : b ≠ 0 := fun he => ht (by rw [← hb,he]; simp)
  obtain ⟨hx,hn,hp,hw⟩ := trace_transform_frame ha0 hb0 (by rw [← ha,hb]; ring)
  refine ⟨a+b,hx,hn,hp,?_⟩
  rw [hw]
  have hh := (trace_heights ht hs ha.symm hb).2.2.2.1
  linarith only [trace_transport ht hs ha.symm hb,h,mul_le_mul_of_nonneg_left hh hd]

theorem switch_of_trace {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (h : TraceBound K δ) : SwitchBound K δ := by
  by_contra hf
  obtain ⟨C,hC⟩ := h
  obtain ⟨x,hx,hn,hp,ht⟩ := trace_failure hd hu hf C
  exact ht.not_ge (hC x hx hn hp)

theorem curves_of_trace (h : ∀ δ : ℝ, 0 < δ → δ < 1 → TraceBound K δ) :
    ∀ L : ℝ, 6 < L → CurveBound K L :=
  curves_of_switch fun δ hd hu => switch_of_trace hd.le hu.le (h δ hd hu)

end FormalDerivative.Szpiro.FieldProfile.Line
