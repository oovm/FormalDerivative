import FormalDerivativeSzpiro.MarkedPythagorean

/-! A degree-four map over the original field sends the marked line
to a pair of complementary squares. Recover the height through its inverse
linear fractional step, before taking the second square. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 900000

variable {K : Type*} [Field K]

def squareLeg (z : K) : K := (1-z^2)/(1+z^2)
def squareCover (z : K) : K := (squareLeg z)^2

theorem squareCover_complement {z : K} (hd : 1+z^2 ≠ 0) :
    1 - squareCover z = (2*z/(1+z^2))^2 := by
  unfold squareCover squareLeg
  field_simp
  ring

variable [NumberField K]

theorem squareCover_regular {z : K} (hz : z ≠ 0) (hn : 1-z^2 ≠ 0) (hd : 1+z^2 ≠ 0) :
    squareCover z ≠ 0 ∧ squareCover z ≠ 1 := by
  refine ⟨pow_ne_zero 2 (div_ne_zero hn hd),?_⟩
  have hs : 1 - squareCover z ≠ 0 := by
    rw [squareCover_complement hd]
    exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero (by norm_num) hz) hd)
  exact (sub_ne_zero.mp hs).symm

noncomputable def coverCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  2 * (logHeight₁ (2:K) + 2 * (totalWeight K * Real.log 2))

theorem squareCover_height {z : K} (hd : 1+z^2 ≠ 0) :
    4 * logHeight₁ z - coverCost K ≤ logHeight₁ (squareCover z) := by
  have he : 1 + squareLeg z = 2/(1+z^2) := by
    unfold squareLeg
    field_simp
    ring
  have hi : (2:K) * (1 + squareLeg z)⁻¹ = 1+z^2 := by
    rw [he,inv_div]
    field_simp
  have h1 := logHeight₁_add_le (1:K) (squareLeg z)
  have h2 := logHeight₁_mul_le (2:K) (1 + squareLeg z)⁻¹
  have h3 := logHeight₁_sub_le (1+z^2) (1:K)
  rw [logHeight₁_one] at h1
  rw [hi,logHeight₁_inv] at h2
  rw [add_sub_cancel_left,logHeight₁_one,logHeight₁_pow] at h3
  rw [squareCover,logHeight₁_pow,coverCost]
  push_cast at h3 ⊢
  linarith only [h1,h2,h3]

end FormalDerivative.Szpiro.FieldProfile.Line
