import FormalDerivativeRiemann.DedekindHolomorphicReadout

/-!
# 不同光滑权重和不同缩放尺度在正实部半平面上相容
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 720000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def zetaScale (m : ℕ) (s : ℂ) : ℂ :=
  ((m ^ Module.finrank ℚ K : ℕ) : ℂ) ^ Module.finrank ℚ K *
    dilationFactor (m ^ Module.finrank ℚ K) s

theorem zetaScale_differentiable (m : ℕ) [NeZero m] :
    Differentiable ℂ (zetaScale K m) := by
  have hn : ((m ^ Module.finrank ℚ K : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne m))
  unfold zetaScale dilationFactor
  exact (differentiable_const _).mul ((differentiable_const _).sub
    ((differentiable_const _).mul ((differentiable_const _).div
      (differentiable_id.const_cpow (Or.inl hn)) (fun _ => cpow_ne_zero_iff.mpr (Or.inl hn)))))

theorem zetaScale_nonzero {m : ℕ} (hm : 1 < m) {s : ℂ} (hs : s.re ≠ 1) :
    zetaScale K m s ≠ 0 :=
  lattice_multiplier_ne_zero K hm _ hs

variable {K} (W V : LogWeight K)

theorem smoothReadout_compatible (m n : ℕ) [NeZero m] [NeZero n] {s : ℂ} (hs : 0 < s.re) :
    smoothReadout W m (Module.finrank ℚ K) s * zetaScale K n s =
      smoothReadout V n (Module.finrank ℚ K) s * zetaScale K m s := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt reLm.isLinear 0
  have hd (w : LogWeight K) (a b : ℕ) [NeZero a] [NeZero b] :
      AnalyticOnNhd ℂ (fun z => smoothReadout w a (Module.finrank ℚ K) z * zetaScale K b z) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact ((smoothReadout_differentiable w a hz).mul
      (zetaScale_differentiable K b z)).differentiableWithinAt
  have ht : (2 : ℂ) ∈ U := by change 0 < (2 : ℂ).re; norm_num
  refine (hd W m n).eqOn_of_preconnected_of_eventuallyEq (hd V n m) hc.isPreconnected ht ?_ hs
  have hnear : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))
  filter_upwards [hnear] with z hz
  rw [smoothReadout_eq W m _ hz, smoothReadout_eq V n _ hz, zetaScale, zetaScale]
  ring

theorem smoothReadout_quotient_eq (m n : ℕ) [NeZero m] [NeZero n] {s : ℂ} (hs : 0 < s.re)
    (hm : zetaScale K m s ≠ 0) (hn : zetaScale K n s ≠ 0) :
    smoothReadout W m (Module.finrank ℚ K) s / zetaScale K m s =
      smoothReadout V n (Module.finrank ℚ K) s / zetaScale K n s :=
  (div_eq_div_iff hm hn).mpr (smoothReadout_compatible W V m n hs)

end FormalDerivativeRiemann.Dedekind
