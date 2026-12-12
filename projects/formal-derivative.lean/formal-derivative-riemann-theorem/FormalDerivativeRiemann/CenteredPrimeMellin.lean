import FormalDerivativeRiemann.ClassicalZeroPole

/-!
# 素幂计数误差的 Mellin 变换与经典 ζ 的中心化对数导数
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 350000


noncomputable def centeredWeight : ℕ → ℂ := (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) - 1

noncomputable def centeredSum (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, centeredWeight n

theorem centeredSum_eq (t : ℝ) :
    centeredSum t = ((Chebyshev.psi t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) := by
  have h : Icc 1 ⌊t⌋₊ = Ioc 0 ⌊t⌋₊ := by
    ext n; simp; omega
  simp [centeredSum, centeredWeight, h, sum_sub_distrib, Chebyshev.psi]

theorem centeredWeight_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries centeredWeight s = centeredReadout s := by
  rw [centeredWeight, LSeries_sub (LSeriesSummable_vonMangoldt hs)
    (LSeriesSummable_one_iff.mpr hs), LSeries_one_eq_riemannZeta hs,
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  simp [centeredReadout, logDeriv, neg_div]

theorem centeredSum_below_one {t : ℝ} (ht : t < 1) : centeredSum t = 0 := by
  simp [centeredSum, Nat.floor_eq_zero.mpr ht]

theorem centeredSum_locallyIntegrable :
    LocallyIntegrableOn centeredSum (Set.Ioi 0) volume := by
  have h := locallyIntegrableOn_mul_sum_Icc centeredWeight (m := 1)
    (le_refl (0 : ℝ)) (locallyIntegrableOn_const (1 : ℂ) (μ := volume))
  simpa only [one_mul] using! h.mono_set Set.Ioi_subset_Ici_self

theorem centeredSum_mellin (s : ℂ) :
    mellin centeredSum (-s) =
      ∫ t in Set.Ioi (1 : ℝ), centeredSum t * (t : ℂ) ^ (-(s+1)) := by
  unfold mellin
  simp only [smul_eq_mul, neg_add_rev, show -(1 : ℂ) + -s = -s - 1 by ring,
    mul_comm _ (centeredSum _)]
  have h (t : ℝ) (ht : t ∉ Set.Ici (1 : ℝ)) :
      centeredSum t * (t : ℂ) ^ (-s-1) = 0 := by
    rw [centeredSum_below_one (lt_of_not_ge ht), zero_mul]
  conv_rhs => rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero h]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    h t (fun h1 => ht (show (0 : ℝ) < t from zero_lt_one.trans_le (show (1 : ℝ) ≤ t from h1))))

theorem centeredReadout_eq_mellin {a : ℝ} (ha : 0 ≤ a)
    (h : (fun n : ℕ => Chebyshev.psi n - (n : ℝ)) =O[atTop] fun n => (n : ℝ)^a)
    {s : ℂ} (hs : 1 < s.re) (hs' : a < s.re) :
    s * mellin centeredSum (-s) = centeredReadout s := by
  have ho : (fun n : ℕ => ∑ k ∈ Icc 1 n, centeredWeight k) =O[atTop]
      fun n => (n : ℝ)^a := by
    rw [← isBigO_norm_left]
    refine (isBigO_norm_left.mpr h).congr_left ?_
    intro n
    have he := centeredSum_eq n
    rw [centeredSum, Nat.floor_natCast] at he
    rw [he, Complex.norm_real]
  have ht : LSeriesSummable centeredWeight s :=
    (LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  rw [← centeredWeight_LSeries hs, LSeries_eq_mul_integral _ ha hs' ht ho, centeredSum_mellin]
  rfl

end FormalDerivativeRiemann.ClassicalZeta
