import FormalDerivativeSzpiro.MarkedTraceControl

/-! Retain the original height cost. Both signs of the same second trace give the same finite support after multiplication by two. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def traceSupport (x : K) : ℝ := chartRad x + chartRad x⁻¹

theorem trace_support_pair {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (he : a^2-b^2 = 1) :
    traceSupport (a+b) = chartRad (2*a) ∧
    traceSupport ((a+1)/b) = chartRad (2*b⁻¹) ∧
    chartRad (2*b⁻¹) = chartRad (2*(b/a)⁻¹) := by
  obtain ⟨hx,hy,tx,ty,_,_,_⟩ := trace_pair ha hb he
  have hp : a+1 ≠ 0 := by intro h; exact hy (by rw [h,zero_div])
  have ht : (a+1)/b + 1*((a+1)/b)⁻¹ = 2*(b/a)⁻¹ := by
    rw [inv_div,inv_div]
    field_simp
    linear_combination -he
  exact ⟨trace_radical hx (Or.inl rfl) tx,trace_radical hy (Or.inr rfl) ty,
    (trace_radical hy (Or.inr rfl) ty).symm.trans (trace_radical hy (Or.inl rfl) ht)⟩

theorem trace_square_support {a b t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (ha : a^2 = t+1) (hb : b^2 = t) :
    traceSupport (a+b) + traceSupport (b/a) ≤
      (∑ i, chartRad (chart t i)) + chartRad (2:K)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => hs (by rw [← ha,h]; simp)
  have hb0 : b ≠ 0 := fun h => ht (by rw [← hb,h]; simp)
  obtain ⟨hx,_,hy⟩ := trace_support_pair ha0 hb0 (by rw [ha,hb]; ring)
  have hc0 : chart t 0 = a^2 := ha.symm
  have hc1 : chart t 1 = (b⁻¹)^2 := by rw [inv_pow,hb]; rfl
  have hc2 : chart t 2 = (b/a)^2 := by rw [div_pow,ha,hb]; rfl
  rw [hx,traceSupport,Fin.sum_univ_three,hc0,hc1,hc2,
    chartRad_square,chartRad_square,chartRad_square]
  linarith only [(trace_radical_window ha0).1,hy,(trace_radical_window (inv_ne_zero hb0)).1,
    (trace_radical_window (inv_ne_zero (div_ne_zero hb0 ha0))).2]

theorem trace_transport {a b t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (ha : a^2 = t+1) (hb : b^2 = t) :
    (∑ i, repeatMass (chart t i)) + traceSupport (a+b) ≤
      2 * logHeight (affine t) + tracePairMass (b/a) + archError K + chartRad (2:K)⁻¹ := by
  have hu (i : Fin 3) : repeatMass (chart t i) + chartRad (chart t i) ≤
      logHeight (affine t) := by
    rw [repeat_eq (regular ht hs i).1,sub_add_cancel]
    exact chart_height_upper t i
  have hw : chart t 2 = (b/a)^2 := by rw [div_pow,ha,hb]; rfl
  have h0 : b/a ≠ 0 := by
    intro h
    exact (regular ht hs 2).1 (by rw [hw,h]; norm_num)
  have hl := chart_height_lower ht hs 2
  rw [hw,logHeight₁_pow] at hl
  push_cast at hl
  have hj := trace_square_support ht hs ha hb
  rw [Fin.sum_univ_three,show traceSupport (b/a) = chartRad (b/a) + chartRad (b/a)⁻¹ from rfl] at hj
  rw [Fin.sum_univ_three,tracePairMass,repeat_eq h0,repeat_eq (inv_ne_zero h0),logHeight₁_inv]
  linarith only [hu 0,hu 1,hu 2,hj,hl]

end FormalDerivative.Szpiro.FieldProfile.Line
