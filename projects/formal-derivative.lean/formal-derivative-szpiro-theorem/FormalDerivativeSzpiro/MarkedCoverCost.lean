import FormalDerivativeSzpiro.MarkedCoverSupport

/-! Keep the savings on each new branch divisor. Repeated primes of
the two factors cannot be charged as fresh support on the cover. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem squareCover_rad {z : K} (hz : z ≠ 0) (h1 : z ≠ 1)
    (hn : 1-z^2 ≠ 0) (hd : 1+z^2 ≠ 0) :
    joint (squareCover z) ≤ joint z + chartRad (1+z)⁻¹ +
      chartRad (1+z^2)⁻¹ + chartRad (2:K)⁻¹ := by
  have hp : 1+z ≠ 0 := by
    intro h
    exact hn (by rw [show 1-z^2 = (1-z)*(1+z) by ring,h,mul_zero])
  obtain ⟨h0,hc⟩ := squareCover_regular hz hn hd
  have ha := markedFee_terms hz h1
  have hb := firstLayer_terms (inv_ne_zero hp)
  have hd' := firstLayer_terms (inv_ne_zero hd)
  have h2 := firstLayer_terms (inv_ne_zero (by norm_num : (2:K) ≠ 0))
  have hab : Function.HasFiniteSupport (fun P : Place K =>
      markedFee P z + firstLayer P (1+z)⁻¹) := ha.add hb
  have habd : Function.HasFiniteSupport (fun P : Place K =>
      markedFee P z + firstLayer P (1+z)⁻¹ + firstLayer P (1+z^2)⁻¹) := hab.add hd'
  have he : (∑ᶠ P : Place K, markedFee P (squareCover z)) ≤
      ∑ᶠ P : Place K, (markedFee P z + firstLayer P (1+z)⁻¹ +
        firstLayer P (1+z^2)⁻¹ + firstLayer P (2:K)⁻¹) :=
    finsum_le_finsum (markedFee_terms h0 hc) (habd.add h2) fun P => cover_local P hn hd
  rw [finsum_add_distrib habd h2,finsum_add_distrib hab hd',finsum_add_distrib ha hb] at he
  exact he

noncomputable def branchSaving (z : K) : ℝ :=
  repeatMass (1+z)⁻¹ + repeatMass (1+z^2)⁻¹

theorem branchSaving_nonneg (z : K) : 0 ≤ branchSaving z :=
  add_nonneg (repeat_nonneg _) (repeat_nonneg _)

theorem squareCover_budget {z : K} (hz : z ≠ 0) (h1 : z ≠ 1)
    (hn : 1-z^2 ≠ 0) (hd : 1+z^2 ≠ 0) :
    joint (squareCover z) + branchSaving z ≤ joint z + 3 * logHeight₁ z + coverCost K / 2 := by
  have hp : 1+z ≠ 0 := by
    intro h
    exact hn (by rw [show 1-z^2 = (1-z)*(1+z) by ring,h,mul_zero])
  have h := squareCover_rad hz h1 hn hd
  have h2 := repeat_nonneg (2:K)⁻¹
  rw [repeat_eq (inv_ne_zero (by norm_num : (2:K) ≠ 0)),logHeight₁_inv] at h2
  have h3 := logHeight₁_add_le 1 z
  have h4 := logHeight₁_add_le 1 (z^2)
  rw [logHeight₁_one] at h3 h4
  rw [logHeight₁_pow] at h4
  rw [branchSaving,repeat_eq (inv_ne_zero hp),repeat_eq (inv_ne_zero hd),
    logHeight₁_inv,logHeight₁_inv,coverCost]
  push_cast at h4
  linarith only [h,h2,h3,h4]

end FormalDerivative.Szpiro.FieldProfile.Line
