import FormalDerivativeSzpiro.MarkedTraceFourthBudget

/-! A height-normalized obstruction entirely on fourth powers in the original field. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

/-- Only the parameter x varies; in particular the field and constant cannot depend on its height. -/
def FourthPointBound (K : Type*) [Field K] [NumberField K] (ε : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : K, x ≠ 0 → x^4 ≠ 1 →
    (1-ε) * logHeight₁ (x^4) ≤ joint (x^4) + C

theorem product_iff_fourth (δ : ℝ) :
    ProductSupportBound K δ ↔ FourthPointBound K (δ/4) := by
  have hm (x : K) : (1-δ/4) * logHeight₁ (x^4) = (4-δ) * logHeight₁ x := by
    rw [logHeight₁_pow]
    push_cast
    ring
  have he (x : K) : x^4 ≠ 1 ↔ x^2-1 ≠ 0 ∧ x^2+1 ≠ 0 := by
    rw [← sub_ne_zero,show x^4-1 = (x^2-1)*(x^2+1) by ring,mul_ne_zero_iff]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    intro x hx h4
    obtain ⟨hn,hp⟩ := (he x).mp h4
    rw [hm]
    exact (hC x hx hn hp).trans (add_le_add_left (trace_fourth_budget hx hn hp).1 _)
  · rintro ⟨C,hC⟩
    refine ⟨C + chartRad (2:K)⁻¹,?_⟩
    intro x hx hn hp
    have h := hC x hx ((he x).mpr ⟨hn,hp⟩)
    rw [hm] at h
    linarith only [h,(trace_fourth_budget hx hn hp).2]

theorem curves_of_fourth_points (h : ∀ ε : ℝ, 0 < ε → ε < 1/4 → FourthPointBound K ε) :
    ∀ L : ℝ, 6 < L → CurveBound K L :=
  curves_of_product_support fun δ hd hu =>
    (product_iff_fourth δ).mpr (h (δ/4) (by linarith) (by linarith))

theorem fourth_obstruction {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hf : ¬ SwitchBound K δ) (C : ℝ) :
    ∃ x : K, x ≠ 0 ∧ x^4 ≠ 1 ∧
      joint (x^4) + C < (1-δ/4) * logHeight₁ (x^4) := by
  by_contra! h
  exact hf (switch_of_trace hd hu ((trace_iff_product_support δ).mpr
    ((product_iff_fourth δ).mpr ⟨C,h⟩)))

end FormalDerivative.Szpiro.FieldProfile.Line
