import FormalDerivativeRiemann.DedekindFrobChannelDichotomy
import FormalDerivativeElementary.NormalWindowPolyScale

/-! A polynomial in the center controls all prime contributions on one fixed support, uniformly in the automorphism. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal
variable {L : Type*} [Field L] [NumberField L]

theorem logBand_card_bound (T : ℝ) :
    ((logBandPrimes T T).card : ℝ) ≤ Real.exp (2*T) := by
  have hi : logBandPrimes T T ⊆ Finset.Icc 1 ⌊Real.exp (2*T)⌋₊ := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_logBandPrimes.mp hp
    refine Finset.mem_Icc.mpr ⟨h.one_le,Nat.le_floor ?_⟩
    have hpos : 0 < (p:ℝ) := by exact_mod_cast h.pos
    exact (Real.log_le_iff_le_exp hpos).mp (by linarith only [(abs_le.mp hp').2])
  have hle := Finset.card_le_card hi
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hle
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.exp_pos _).le)

noncomputable def placeWindowPoly (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b c T : ℝ) : ℝ[X] :=
  ∑ p ∈ logBandPrimes T T, C (placeLogWeight g p) *
    (normalWindowPoly v b (normalPolyOrder c T)).comp (C (Real.log p) - X)

theorem placeWindowPoly_degree (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b c T : ℝ) :
    (placeWindowPoly g v b c T).natDegree ≤ 2*normalPolyOrder c T := by
  unfold placeWindowPoly
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  have h : (C (Real.log p) - X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul (normalWindowPoly_degree _ _ _) h).trans
    (by simp))

theorem placeWindowPoly_fixed_error (g : L ≃ₐ[ℚ] L) {c T b Y : ℝ} (hc : 0 < c)
    (hb : 0 ≤ b) (hT : b ≤ T) {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) (hv' : (v:ℝ) = c*T)
    (hY : Y ∈ Set.Icc 0 (2*T)) :
    |(∑ p ∈ logBandPrimes T T, movingPlaceTerm g v b Y p) -
      (placeWindowPoly g v b c T).eval Y| ≤ Real.exp (-3*T) := by
  rw [placeWindowPoly,eval_finsetSum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p ∈ logBandPrimes T T, Real.exp (-5*T) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hx := abs_le.mp (mem_logBandPrimes.mp hp).2
      have hh : |Real.log p - Y| ≤ 2*T :=
        abs_le.mpr ⟨by linarith only [hx.1,hY.2],by linarith only [hx.2,hY.1]⟩
      rw [movingPlaceTerm,eval_mul,eval_C,eval_comp,eval_sub,eval_C,eval_X,
        ← mul_sub,abs_mul,abs_of_nonneg (placeLogWeight_mem g p).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (placeLogWeight_mem g p).2).trans
        (normalWindowPoly_uniform hc hb hT hv hv' hh)
    _ ≤ Real.exp (-3*T) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (logBand_card_bound T) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,show 2*T + -5*T = -3*T by ring]

end FormalDerivativeRiemann.Dedekind
