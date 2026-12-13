import FormalDerivativeRiemann.DedekindWindowFactor

/-! Local integrability comes from the convergent moment at 2.
At the origin no growth assumption is needed. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem bilinearWindow_local :
    LocallyIntegrableOn (scaleWindow (bilinearStep K)) (Set.Ioi 0) := by
  let W := scaleWindow (bilinearStep K)
  have hw : IntegrableOn (fun x : ℝ => (x:ℂ)^(-(2:ℂ)-1) • W x) (Set.Ioi 0) :=
    (bilinearWindow_transform K (s := 2) (by norm_num)).1
  have hcont : ContinuousOn (fun x : ℝ => (x:ℂ)^(3:ℕ)) (Set.Ioi 0) := by fun_prop
  have hm := hw.locallyIntegrableOn.continuousOn_mul hcont isOpen_Ioi.isLocallyClosed
  apply hm.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  have h0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
  change (x:ℂ)^(3:ℕ) * ((x:ℂ)^(-(2:ℂ)-1) • W x) = W x
  rw [smul_eq_mul, show (-(2:ℂ)-1) = -((3:ℕ):ℂ) by norm_num, cpow_neg, cpow_natCast,
    mul_inv_cancel_left₀ (pow_ne_zero _ h0)]

theorem bilinearWindow_small {x : ℝ} (hx : x < 1/2) :
    scaleWindow (bilinearStep K) x = 0 := by
  unfold scaleWindow
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  have hu' : u ≤ 2 := hu.2
  have h : u*x < 1 := by nlinarith [hu.1]
  simp [bilinearStep,Nat.floor_eq_zero.mpr h,inverseBilinear]

theorem bilinearWindow_analytic {a : ℝ}
    (h : scaleWindow (bilinearStep K) =O[atTop] fun x => x^a) {s : ℂ} (hs : a < s.re) :
    AnalyticAt ℂ (fun z => mellin (scaleWindow (bilinearStep K)) (-z)) s := by
  let W := scaleWindow (bilinearStep K)
  have ht : W =O[atTop] fun t => t^(-(-a)) := by rw [neg_neg]; exact h
  have hd : DifferentiableOn ℂ (fun z => mellin W (-z)) {z : ℂ | a < z.re} := by
    intro z hz
    have hb : W =O[𝓝[>] 0] fun t => t^(-(-z.re-1)) := by
      apply IsBigO.of_bound 1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
        with t h'
      rw [show W t = 0 from bilinearWindow_small K h', norm_zero,one_mul]
      exact norm_nonneg _
    have hm := mellin_differentiableAt_of_isBigO_rpow (s := -z) (a := -a) (b := -z.re-1)
      (bilinearWindow_local K) ht (by rw [neg_re]; exact neg_lt_neg hz) hb (by rw [neg_re]; linarith)
    exact (hm.comp z (differentiableAt_id.neg)).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const continuous_re) s hs

end FormalDerivativeRiemann.Dedekind
