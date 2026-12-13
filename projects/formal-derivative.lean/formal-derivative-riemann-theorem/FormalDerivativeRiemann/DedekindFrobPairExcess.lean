import FormalDerivativeRiemann.DedekindFrobCenteredCell

/-! At a large dyadic excess, no partition with sufficiently few occupied
classes can explain the second moment by the diagonal alone. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Asymptotics

variable {P : ℚ[X]} {g : P.Gal} {p : ℕ} {α η : ℝ} {κ : Type*}

theorem endpointExcess.forces_pairs (h : endpointExcess P g 2 α p) (ho : Odd p)
    (c : ℕ → κ) (hc : 8 * ((dyadicCells p).image c).card * (Real.log p + 1)^2 ≤
      (p:ℝ)^(1-2*α)) :
    (p:ℝ)^(-2*α)/2 < ((dyadicCells p).image c).card *
      withinFiberPairs (dyadicCells p) (centeredCell P g) c := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr h.1.pos
  have hs : (p:ℝ)^(-α) < ∑ k ∈ dyadicCells p, centeredCell P g k := by
    rw [centeredCell_sum g ho]
    linarith only [h.2]
  have he := (pow_lt_pow_left₀ hs (by positivity) (by decide : (2:ℕ) ≠ 0)).trans_le
    (sum_sq_le_fiber_pairs (dyadicCells p) (centeredCell P g) c)
  have hpow : (p:ℝ)^(-2*α) = ((p:ℝ)^(-α))^2 := by
    rw [show -2*α = -α + -α by ring,Real.rpow_add hp,sq]
  rw [show 1-2*α = -2*α + 1 by ring,Real.rpow_add hp,Real.rpow_one] at hc
  have hd := mul_le_mul_of_nonneg_left (centeredCell_diagonal g h.1.pos)
    (Nat.cast_nonneg (α := ℝ) ((dyadicCells p).image c).card)
  rw [← mul_div_assoc, le_div_iff₀ hp] at hd
  rw [← hpow] at he
  have hdiag : ((dyadicCells p).image c).card *
      (∑ k ∈ dyadicCells p, (centeredCell P g k)^2) ≤ (p:ℝ)^(-2*α)/2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc,hd]
  linarith only [he,hdiag]

theorem dyadic_partition_budget (hη : η < 1-2*α) :
    ∀ᶠ p : ℕ in atTop, 8 * (p:ℝ)^η * (Real.log p + 1)^2 ≤ (p:ℝ)^(1-2*α) := by
  let t := (1-2*α-η)/2
  have ht : 0 < t := half_pos (sub_pos.mpr hη)
  have h := ((isLittleO_log_rpow_atTop ht).const_mul_left (6:ℝ)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1), hl.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with p hp hlog hp1
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp1
  change 1 ≤ Real.log (p:ℝ) at hlog
  have hl0 := zero_le_one.trans hlog
  change ‖6 * Real.log p‖ ≤ 1 * ‖(p:ℝ)^t‖ at hp
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at hp
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 6 * Real.log p) hp 2
  have hsq' : 8 * (Real.log p + 1)^2 ≤ ((p:ℝ)^t)^2 := by
    have haux := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log p + 1)
      (show Real.log p + 1 ≤ 2 * Real.log p by linarith only [hlog]) 2
    linarith only [hsq,haux,sq_nonneg (Real.log p)]
  have he : (p:ℝ)^(1-2*α) = (p:ℝ)^η * ((p:ℝ)^t)^2 := by
    rw [show 1-2*α = η + (t+t) by unfold t; ring, Real.rpow_add hp0, Real.rpow_add hp0,sq]
  rw [he,mul_comm 8,mul_assoc]
  exact mul_le_mul_of_nonneg_left hsq' (by positivity)

/-- The input threshold is independent of the eventual partition. -/
theorem endpointExcess.pairs_uniform (hη : η < 1-2*α) :
    ∀ᶠ p : ℕ in atTop, ∀ g : P.Gal, endpointExcess P g 2 α p → ∀ c : ℕ → κ,
      (((dyadicCells p).image c).card : ℝ) ≤ (p:ℝ)^η →
      (p:ℝ)^(-2*α)/2 < ((dyadicCells p).image c).card *
        withinFiberPairs (dyadicCells p) (centeredCell P g) c := by
  filter_upwards [dyadic_partition_budget hη,eventually_gt_atTop 2] with p hb hp
  intro g h c hc
  exact h.forces_pairs (h.1.odd_of_ne_two hp.ne') c
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 8))
      (sq_nonneg _)).trans hb)

end FormalDerivativeRiemann.Dedekind
