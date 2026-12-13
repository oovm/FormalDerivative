import FormalDerivativeSzpiro.MarkedTracePair

/-! Each orientation of either trace has height at most a quarter of the height of the original triple, up to a field constant. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem trace_heights {a b t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0)
    (ha : a^2 = t+1) (hb : b^2 = t) :
    let H := logHeight (affine t)
    let x := a+b
    let y := (a+1)/b
    2*logHeight₁ a ≤ H ∧ 2*logHeight₁ b⁻¹ ≤ H ∧ 2*logHeight₁ (b/a) ≤ H ∧
      4*logHeight₁ x ≤ H + coverCost K ∧ 4*logHeight₁ y ≤ H + coverCost K := by
  have ha0 : a ≠ 0 := fun h => hs (by rw [← ha,h]; simp)
  have hb0 : b ≠ 0 := fun h => ht (by rw [← hb,h]; simp)
  obtain ⟨_,_,_,_,_,hx,hy⟩ := trace_pair ha0 hb0 (by rw [ha,hb]; ring)
  have h0 := chart_height_upper t 0
  have h1 := chart_height_upper t 1
  have h2 := chart_height_upper t 2
  change logHeight₁ (t+1) ≤ _ at h0
  change logHeight₁ t⁻¹ ≤ _ at h1
  change logHeight₁ (t/(t+1)) ≤ _ at h2
  rw [← ha,logHeight₁_pow] at h0
  rw [← hb,← inv_pow,logHeight₁_pow] at h1
  rw [← ha,← hb,← div_pow,logHeight₁_pow] at h2
  rw [hb] at h1 h2
  push_cast at h0 h1 h2
  refine ⟨h0,h1,h2,?_,?_⟩
  · have hl := logHeight₁_sub_le (1:K) (b/a)
    have hm := logHeight₁_mul_le (2:K) (1-b/a)⁻¹
    have hu := logHeight₁_sub_le (2*(1-b/a)⁻¹) (1:K)
    rw [logHeight₁_one] at hl
    rw [logHeight₁_inv] at hm
    rw [← hx,logHeight₁_one,logHeight₁_pow] at hu
    push_cast at hu
    unfold coverCost
    linarith only [hl,hm,hu,h2]
  · have hl := logHeight₁_sub_le a (1:K)
    have hm := logHeight₁_mul_le (2:K) (a-1)⁻¹
    have hu := logHeight₁_add_le (2*(a-1)⁻¹) (1:K)
    rw [logHeight₁_one] at hl
    rw [logHeight₁_inv] at hm
    rw [← hy,logHeight₁_one,logHeight₁_pow] at hu
    push_cast at hu
    unfold coverCost
    linarith only [hl,hm,hu,h0]

theorem trace_orientation {x : K} (hx : x ≠ 0) :
    max (repeatMass x) (repeatMass x⁻¹) ≤ logHeight₁ x := by
  rw [repeat_eq hx,repeat_eq (inv_ne_zero hx),logHeight₁_inv]
  exact max_le (sub_le_self _ (chartRad_nonneg _)) (sub_le_self _ (chartRad_nonneg _))

end FormalDerivative.Szpiro.FieldProfile.Line
