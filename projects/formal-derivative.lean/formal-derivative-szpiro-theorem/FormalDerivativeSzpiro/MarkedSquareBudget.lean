import FormalDerivativeSzpiro.MarkedSquareFrame

/-! It suffices to bound the total remaining mass on the three
square charts of a single point, including all infinite places. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

def squareBudget (K : Type*) [Field K] [NumberField K] (ε C : ℝ) : Prop :=
  ∀ t : K, t ≠ 0 → t+1 ≠ 0 → (∀ i, ∃ x : K, chart t i = x^2) →
    ∑ i, repeatMass (chart t i) ≤ (2+ε) * logHeight (affine t) + C

theorem squareBudget_complement {ε C : ℝ} (he : ε ≤ 1) (hb : squareBudget K ε C)
    {y a b : K} (hy : y ≠ 0) (h1 : y ≠ 1) (ha : y = a^2) (hc : 1-y = b^2) :
    (1-ε) * logHeight₁ y ≤ joint y + C + 3 * archError K := by
  have hn := sub_ne_zero.mpr h1.symm
  have ht : squareFrame y ≠ 0 := div_ne_zero hy hn
  have hs : squareFrame y + 1 ≠ 0 := by rw [squareFrame_add h1]; exact inv_ne_zero hn
  have hu : -y+1 ≠ 0 := by rwa [add_comm,← sub_eq_add_neg]
  have hsum := hb _ ht hs (squareFrame_charts h1 ha hc)
  obtain ⟨hh,hr⟩ := squareFrame_invariants hy h1
  have hl := parameter_le (neg_ne_zero.mpr hy) hu
  rw [logHeight₁_neg,← logHeight_smul_eq_logHeight (jac (-y))
    (mul_ne_zero (neg_ne_zero.mpr hy) hu),← scale_jac (neg_ne_zero.mpr hy) hu] at hl
  have hheight : logHeight₁ y ≤ logHeight (affine (squareFrame y)) := by rw [hh]; exact hl
  have hrad := (chartRad_sum ht hs).trans hr
  have hlow (i : Fin 3) : logHeight (affine (squareFrame y)) - archError K ≤
      repeatMass (chart (squareFrame y) i) + chartRad (chart (squareFrame y) i) := by
    rw [repeat_eq (regular ht hs i).1,sub_add_cancel]
    exact chart_height_lower ht hs i
  rw [Fin.sum_univ_three] at hrad hsum
  linarith only [mul_le_mul_of_nonneg_left hheight (sub_nonneg.mpr he),
    hlow 0,hlow 1,hlow 2,hrad,hsum]

theorem squareBudget_pullback {ε C : ℝ} (he : ε ≤ 1) (hb : squareBudget K ε C)
    {z : K} (hz : z ≠ 0) (h1 : z ≠ 1) (hn : 1-z^2 ≠ 0) (hd : 1+z^2 ≠ 0) :
    (1-4*ε) * logHeight₁ z + branchSaving z ≤
      joint z + (C + 3 * archError K + (1-ε)*coverCost K + coverCost K / 2) := by
  obtain ⟨h0,hc⟩ := squareCover_regular hz hn hd
  have h := squareBudget_complement he hb h0 hc
    (show squareCover z = (squareLeg z)^2 from rfl) (squareCover_complement hd)
  linarith only [h, mul_le_mul_of_nonneg_left (squareCover_height hd) (sub_nonneg.mpr he),
    squareCover_budget hz h1 hn hd]

end FormalDerivative.Szpiro.FieldProfile.Line
