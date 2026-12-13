import FormalDerivativeSzpiro.MarkedTraceDisjoint

/-! The joint first-layer budget is a single radical with slope four and the same margin. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_product_window {x : K} (hx : x ≠ 0) (hn : x^2-1 ≠ 0) (hp : x^2+1 ≠ 0) :
    let A := traceSupport (x * traceTransform x) +
      tracePairMass (traceTransform x) - traceSupport x
    4 * logHeight₁ x - (coverCost K + archError K) ≤ A ∧
      A ≤ 4 * logHeight₁ x + 2 * traceCost K + archError K := by
  obtain ⟨a,b,ha,hb,he,hx',hH⟩ := trace_frame_inverse hx hn hp
  have ht := pow_ne_zero 2 hb
  have ha' : a^2 = b^2+1 := by linear_combination he
  have hs : b^2+1 ≠ 0 := by rw [← ha']; exact pow_ne_zero 2 ha
  have hw := (trace_transform_frame ha hb he).2.2.2
  have hh := trace_heights ht hs ha' (rfl : b^2 = b^2)
  have hu := hh.2.2.1
  have hj := hh.2.2.2.1
  rw [hx'] at hw hj
  have hl := chart_height_lower ht hs 2
  rw [show chart (b^2) 2 = (b/a)^2 by rw [div_pow,ha']; rfl,logHeight₁_pow] at hl
  push_cast at hl
  dsimp only
  rw [trace_product_support hx hn hp,hw,tracePairMass,repeat_eq (div_ne_zero hb ha),
    repeat_eq (inv_ne_zero (div_ne_zero hb ha)),logHeight₁_inv]
  unfold traceSupport
  constructor <;> linarith only [hl,hu,hj,hH]

def ProductSupportBound (K : Type*) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : K, x ≠ 0 → x^2-1 ≠ 0 → x^2+1 ≠ 0 →
    (4-δ) * logHeight₁ x ≤ traceSupport (x * traceTransform x) + C

theorem trace_iff_product_support (δ : ℝ) : TraceBound K δ ↔ ProductSupportBound K δ := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C + coverCost K + archError K,?_⟩
    intro x hx hn hp
    linarith only [(trace_product_window hx hn hp).1,hC x hx hn hp]
  · rintro ⟨C,hC⟩
    refine ⟨C + 2 * traceCost K + archError K,?_⟩
    intro x hx hn hp
    linarith only [(trace_product_window hx hn hp).2,hC x hx hn hp]

theorem curves_of_product_support (h : ∀ δ : ℝ, 0 < δ → δ < 1 → ProductSupportBound K δ) :
    ∀ L : ℝ, 6 < L → CurveBound K L :=
  curves_of_trace fun δ hd hu => (trace_iff_product_support δ).mpr (h δ hd hu)

end FormalDerivative.Szpiro.FieldProfile.Line
