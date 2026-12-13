import FormalDerivativeRiemann.DedekindArchDecay

/-! The sum over nonzero ideals has rapid decay and is locally integrable on positive scales. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace Complex MeasureTheory Filter Topology Asymptotics
set_option autoImplicit false
set_option maxHeartbeats 950000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealTheta := idealDilation K (archProfile K)

theorem idealTheta_measurable : Measurable (idealTheta K) := by
  have hn : 0 < nrRealPlaces K + 2 * nrComplexPlaces K := by
    rw [card_add_two_mul_card_eq_rank]
    exact Module.finrank_pos
  have hm := (signatureProfile_mellin _ _ hn (show 0 < (1 : ℂ).re by simp)).1
  unfold idealTheta idealDilation archProfile
  apply Measurable.tsum
  intro n
  exact measurable_const.mul (hm.comp (by fun_prop))

theorem idealTheta_bound {k : ℕ} (hk : 1 < k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t →
      Summable (fun n : ℕ => normCount K n * archProfile K (n * t)) ∧
      ‖idealTheta K t‖ ≤ B / t^k := by
  obtain ⟨C,hC,hc⟩ := archProfile_power_bound K (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hc
  have h : Summable (LSeries.term (normCount K) (k : ℂ)) :=
    (normCount_summable_iff K).mpr (by rw [natCast_re]; exact_mod_cast hk)
  refine ⟨(∑' n, ‖LSeries.term (normCount K) (k : ℂ) n‖) * C,
    mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) hC, ?_⟩
  intro t ht
  have he (n : ℕ) : ‖normCount K n * archProfile K (n * t)‖ ≤
      ‖LSeries.term (normCount K) (k : ℂ) n‖ * (C / t^k) := by
    by_cases hn : n = 0
    · simp [hn]
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_mul, LSeries.norm_term_eq, ite_eq_right hn, natCast_re, Real.rpow_natCast]
    have h' := (le_div_iff₀ (pow_pos (mul_pos hp ht) k)).mpr (hc _ (mul_pos hp ht))
    refine (mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans_eq ?_
    rw [mul_pow]; ring
  have hs := (h.norm.mul_right (C / t^k)).of_norm_bounded he
  refine ⟨hs, (norm_tsum_le_tsum_norm hs.norm).trans ?_⟩
  refine (hs.norm.tsum_le_tsum he (h.norm.mul_right _)).trans_eq ?_
  rw [tsum_mul_right, mul_div_assoc]

theorem idealTheta_locallyIntegrable : LocallyIntegrableOn (idealTheta K) (Set.Ioi 0) := by
  obtain ⟨B,_,h⟩ := idealTheta_bound K (by decide : 1 < 2)
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro S hS hcomp
  have hc : ContinuousOn (fun t : ℝ => B / t^2) S :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => (pow_pos (show 0 < t from hS ht) 2).ne')
  apply (hc.integrableOn_compact hcomp).mono' (idealTheta_measurable K).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hcomp.measurableSet] with t ht
  exact (h t (hS ht)).2

theorem idealTheta_rapid (r : ℝ) :
    idealTheta K =O[atTop] fun t : ℝ => t ^ r := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (-r))
  have hk' : 1 < k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk)
  obtain ⟨B,hB,h⟩ := idealTheta_bound K hk'
  refine IsBigO.of_bound B ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hp := zero_lt_one.trans_le ht
  apply (h t hp).2.trans
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), div_eq_mul_inv, ← Real.rpow_natCast,
    ← Real.rpow_neg hp.le]
  apply mul_le_mul_of_nonneg_left _ hB
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith [le_max_right (1 : ℝ) (-r)])

end FormalDerivativeRiemann.Dedekind
