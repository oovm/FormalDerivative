import FormalDerivativeSzpiro.MarkedTraceSupport

/-! A square frame has two simultaneous signed traces in the original field. Their parameters are related by a fixed fractional linear map. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K]

theorem trace_pair {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (he : a^2 - b^2 = 1) :
    let x := a+b
    let y := (a+1)/b
    x ≠ 0 ∧ y ≠ 0 ∧ x + 1*x⁻¹ = 2*a ∧ y + (-1)*y⁻¹ = 2*b⁻¹ ∧
      (x-1)*y = x+1 ∧ x^2 = 2*(1-b/a)⁻¹-1 ∧ y^2 = 2*(a-1)⁻¹+1 := by
  have hp : (a+b)*(a-b) = 1 := by linear_combination he
  have hq : (a+1)*(a-1) = b^2 := by linear_combination he
  obtain ⟨hx,hm⟩ := mul_ne_zero_iff.mp (show (a+b)*(a-b) ≠ 0 by rw [hp]; exact one_ne_zero)
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (show (a+1)*(a-1) ≠ 0 by rw [hq]; exact pow_ne_zero _ hb)
  dsimp only
  refine ⟨hx,div_ne_zero h1 hb,?_,?_,?_,?_,?_⟩
  · rw [inv_eq_of_mul_eq_one_right hp]
    ring
  · field_simp
    linear_combination he
  · field_simp
    linear_combination he
  · have hh : (1-b/a)⁻¹ = a*(a+b) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ ha,mul_comm,hp]
    rw [hh]
    linear_combination -he
  · field_simp
    linear_combination (a+1) * he

variable [NumberField K]

theorem repeat_square_exact {r : K} (hr : r ≠ 0) :
    repeatMass (r^2) = logHeight₁ r + repeatMass r := by
  rw [repeat_eq (pow_ne_zero _ hr),repeat_eq hr,chartRad_square,logHeight₁_pow]
  push_cast
  ring

noncomputable def traceCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  logHeight₁ (2:K) + totalWeight K * Real.log 2

theorem trace_repeat_lower {x r e : K} (hx : x ≠ 0) (hr : r ≠ 0)
    (he : e = 1 ∨ e = -1) (ht : x + e*x⁻¹ = 2*r) :
    repeatMass r ≤ repeatMass x + repeatMass x⁻¹ + traceCost K := by
  have hv : logHeight₁ (e*x⁻¹) = logHeight₁ x := by
    rcases he with rfl|rfl <;> simp [logHeight₁_inv,logHeight₁_neg]
  have h := logHeight₁_add_le x (e*x⁻¹)
  rw [ht,hv] at h
  have hd := logHeight₁_mul_le (2:K)⁻¹ (2*r)
  rw [inv_mul_cancel_left₀ (by norm_num : (2:K) ≠ 0),logHeight₁_inv] at hd
  rw [repeat_eq hr,repeat_eq hx,repeat_eq (inv_ne_zero hx),logHeight₁_inv,traceCost]
  linarith only [h,hd,trace_radical hx he ht,(trace_radical_window hr).1]

end FormalDerivative.Szpiro.FieldProfile.Line
