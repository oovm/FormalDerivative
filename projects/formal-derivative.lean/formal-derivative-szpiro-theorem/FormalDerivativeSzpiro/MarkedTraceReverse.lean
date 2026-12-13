import FormalDerivativeSzpiro.MarkedTraceCriterion

/-! The inverse parametrization is defined over the original field. Recover both support costs from the same point, allowing the two dyadic losses. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_frame_inverse {x : K} (hx : x ≠ 0) (hn : x^2-1 ≠ 0) (hp : x^2+1 ≠ 0) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a^2-b^2 = 1 ∧ a+b = x ∧
      logHeight (affine (b^2)) ≤ 4 * logHeight₁ x + 2 * traceCost K + archError K := by
  let a := (x+x⁻¹)*(2:K)⁻¹
  let b := (x-x⁻¹)*(2:K)⁻¹
  have ha : a ≠ 0 := by
    rw [show a = (x^2+1)/(2*x) by unfold a; field_simp]
    exact div_ne_zero hp (mul_ne_zero (by norm_num) hx)
  have hb : b ≠ 0 := by
    rw [show b = (x^2-1)/(2*x) by unfold b; field_simp]
    exact div_ne_zero hn (mul_ne_zero (by norm_num) hx)
  refine ⟨a,b,ha,hb,?_,?_,?_⟩
  · unfold a b
    field_simp
    ring
  · unfold a b
    field_simp
    ring
  · have hm := logHeight₁_mul_le (x-x⁻¹) (2:K)⁻¹
    have hs := logHeight₁_sub_le x x⁻¹
    rw [logHeight₁_inv] at hm hs
    have hh := affine_height (pow_ne_zero 2 hb)
    rw [logHeight₁_pow] at hh
    push_cast at hh
    unfold traceCost
    unfold b at hh ⊢
    linarith only [hm,hs,hh]

theorem trace_transport_reverse {a b t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (ha : a^2 = t+1) (hb : b^2 = t) :
    2 * logHeight (affine t) + tracePairMass (b/a) ≤
      (∑ i, repeatMass (chart t i)) + traceSupport (a+b) +
      3 * archError K + 2 * chartRad (2:K)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => hs (by rw [← ha,h]; simp)
  have hb0 : b ≠ 0 := fun h => ht (by rw [← hb,h]; simp)
  obtain ⟨hx,_,hy⟩ := trace_support_pair ha0 hb0 (by rw [ha,hb]; ring)
  have hc0 : chart t 0 = a^2 := ha.symm
  have hc1 : chart t 1 = (b⁻¹)^2 := by rw [inv_pow,hb]; rfl
  have hc2 : chart t 2 = (b/a)^2 := by rw [div_pow,ha,hb]; rfl
  have hl (i : Fin 3) : logHeight (affine t) - archError K ≤
      repeatMass (chart t i) + chartRad (chart t i) := by
    rw [repeat_eq (regular ht hs i).1,sub_add_cancel]
    exact chart_height_lower ht hs i
  have hu := chart_height_upper t 2
  rw [hc2,logHeight₁_pow] at hu
  push_cast at hu
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  rw [hc0,chartRad_square] at h0
  rw [hc1,chartRad_square] at h1
  rw [hc2,chartRad_square] at h2
  have hw := div_ne_zero hb0 ha0
  rw [Fin.sum_univ_three,hc0,hc1,hc2,hx,tracePairMass,repeat_eq hw,repeat_eq (inv_ne_zero hw),
    logHeight₁_inv]
  linarith only [hu,h0,h1,h2,hy,(trace_radical_window ha0).2,
    (trace_radical_window (inv_ne_zero hb0)).2,(trace_radical_window (inv_ne_zero hw)).1]

end FormalDerivative.Szpiro.FieldProfile.Line
