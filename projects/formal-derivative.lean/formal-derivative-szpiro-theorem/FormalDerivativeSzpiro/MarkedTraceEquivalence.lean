import FormalDerivativeSzpiro.MarkedTraceReverse

/-! The trace inequality for all margins is equivalent to the marked three-point inequality. A fixed reverse margin loses a factor of four. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_of_switch {δ : ℝ} (hd : 0 ≤ δ) (h : SwitchBound K (δ/4)) :
    TraceBound K δ := by
  obtain ⟨C,hC⟩ := squareBudget_of_switch h
  refine ⟨C + 3 * archError K + 2 * chartRad (2:K)⁻¹ +
    δ/4 * (2 * traceCost K + archError K),?_⟩
  intro x hx hn hp
  obtain ⟨a,b,ha,hb,he,hx',hH⟩ := trace_frame_inverse hx hn hp
  have ht := pow_ne_zero 2 hb
  have ha' : a^2 = b^2+1 := by linear_combination he
  have hs : b^2+1 ≠ 0 := by rw [← ha']; exact pow_ne_zero 2 ha
  have hq : ∀ i, ∃ v : K, chart (b^2) i = v^2 := by
    intro i
    fin_cases i
    · exact ⟨a,ha'.symm⟩
    · exact ⟨b⁻¹,by rw [inv_pow]; rfl⟩
    · exact ⟨b/a,by rw [div_pow,ha']; rfl⟩
  have hc := hC _ ht hs hq
  have hr := trace_transport_reverse ht hs ha' (rfl : b^2 = b^2)
  have hw := (trace_transform_frame ha hb he).2.2.2
  rw [hx'] at hw hr
  rw [hw]
  linarith only [hc,hr,mul_le_mul_of_nonneg_left hH hd]

theorem trace_iff_switch :
    (∀ δ : ℝ, 0 < δ → δ < 1 → TraceBound K δ) ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 → SwitchBound K δ := by
  constructor
  · exact fun h δ hd hu => switch_of_trace hd.le hu.le (h δ hd hu)
  · exact fun h δ hd hu => trace_of_switch hd.le (h (δ/4) (by linarith) (by linarith))

end FormalDerivative.Szpiro.FieldProfile.Line
