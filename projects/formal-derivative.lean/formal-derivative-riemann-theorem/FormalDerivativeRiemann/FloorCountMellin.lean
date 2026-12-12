import FormalDerivativeRiemann.IntervalPrimeProduct

/-!
# 取整读数的 Mellin 变换与真实 ζ 函数
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


noncomputable def floorCount (x : ℝ) : ℂ := ⌊x⌋₊

theorem floorCount_eq (x : ℝ) : floorCount x = ∑ _k ∈ Icc 1 ⌊x⌋₊, (1 : ℂ) := by
  simp [floorCount, Nat.card_Icc]

theorem mellin_small_zero {f : ℝ → ℂ} (h : ∀ t, 0 < t → t < 1 → f t = 0) (b : ℝ) :
    f =O[𝓝[>] 0] fun t : ℝ => t^(-b) := by
  refine IsBigO.of_bound' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht h1
  rw [h t ht h1, norm_zero]
  exact norm_nonneg _

theorem floorCount_convergent {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent floorCount (-s) := by
  have hc : LocallyIntegrableOn floorCount (Set.Ioi 0) volume := by
    have h := locallyIntegrableOn_mul_sum_Icc (fun _ => (1 : ℂ)) (m := 1)
      (le_refl (0 : ℝ)) (locallyIntegrableOn_const (1 : ℂ) (μ := volume))
    unfold floorCount
    simpa [Nat.card_Icc] using! h.mono_set Set.Ioi_subset_Ici_self
  apply mellinConvergent_of_isBigO_rpow (a := -1) (b := -s.re-1) hc _ (by
    rw [neg_re]; linarith) (mellin_small_zero (by
      intro t _ ht; simp [floorCount, Nat.floor_eq_zero.mpr ht]) _) (by rw [neg_re]; linarith)
  refine IsBigO.of_bound' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [floorCount, Real.norm_of_nonneg ht] using Nat.floor_le ht

theorem floorCount_mellin {s : ℂ} (hs : 1 < s.re) :
    s * mellin floorCount (-s) = riemannZeta s := by
  have h : (fun n : ℕ => ∑ _k ∈ Icc 1 n, (1 : ℂ)) =O[atTop] fun n => (n : ℝ)^(1:ℝ) := by
    apply IsBigO.of_bound'
    exact Eventually.of_forall fun n => by simp [Nat.card_Icc]
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.mpr hs) h]
  congr 1
  unfold mellin
  simp only [smul_eq_mul, Pi.one_apply, ← floorCount_eq, neg_add_rev,
    show -(1 : ℂ) + -s = -s - 1 by ring, mul_comm _ (floorCount _)]
  have hz (t : ℝ) (ht : t ∉ Set.Ici (1 : ℝ)) :
      floorCount t * (t : ℂ) ^ (-s-1) = 0 := by
    simp [floorCount, Nat.floor_eq_zero.mpr (show t < 1 from lt_of_not_ge ht)]
  conv_rhs => rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    hz t (fun h1 => ht (show (0 : ℝ) < t from zero_lt_one.trans_le (show (1 : ℝ) ≤ t from h1))))

end FormalDerivativeRiemann.ClassicalZeta
