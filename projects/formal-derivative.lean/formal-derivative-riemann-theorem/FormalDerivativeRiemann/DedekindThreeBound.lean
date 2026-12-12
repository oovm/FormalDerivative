import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import FormalDerivativeRiemann.DedekindVerticalMellin

/-!
# 横向积分三点正性，得到实际 ζ 模长乘积的下界
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


/-- 在一个点归一化后取复对数，实部导数不受对数分支影响。 -/
theorem horizontal_log_norm {f : ℂ → ℂ} {x : ℝ} {z : ℂ}
    (hd : DifferentiableAt ℂ f (x+z)) (hn : f (x+z) ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log ‖f (u+z)‖) (logDeriv f (x+z)).re x := by
  have h := hd.hasDerivAt.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).add_const z)
  have hs := (h.div_const (f (x+z))).clog (by
    simp only [Function.comp_apply, div_self hn]; exact Complex.one_mem_slitPlane)
  simp only [Function.comp_apply, div_self hn, div_one, mul_one] at hs
  have hl := hs.real_of_complex.add_const (Real.log ‖f (x+z)‖)
  refine hl.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun t : ℝ => f (t+z)) x :=
    hd.continuousAt.tendsto.comp ((continuous_ofReal.tendsto x).add_const z)
  filter_upwards [hc.eventually_ne hn] with t ht
  simp only [Complex.log_re, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr hn), sub_add_cancel]

noncomputable def threeLog (z : ℂ) (σ : ℝ) : ℝ :=
  3 * Real.log ‖dedekindZeta K σ‖ + 4 * Real.log ‖dedekindZeta K (σ+z)‖ +
    Real.log ‖dedekindZeta K (σ+(z+z))‖

theorem threeLog_hasDerivAt {z : ℂ} (hz : z.re = 0) {σ : ℝ} (hs : 1 < σ) :
    HasDerivAt (threeLog K z) (3 * (logDeriv (dedekindZeta K) σ).re +
      4 * (logDeriv (dedekindZeta K) (σ+z)).re +
      (logDeriv (dedekindZeta K) (σ+(z+z))).re) σ := by
  have h (w : ℂ) (hw : w.re = 0) := horizontal_log_norm (f := dedekindZeta K) (x := σ)
    (z := w) (dedekindZeta_hasDerivAt K (by simpa [hw])).differentiableAt
      (dedekindZeta_ne_zero K (by simpa [hw]))
  have h₀ := h 0 rfl
  simp only [add_zero] at h₀
  exact ((h₀.const_mul 3).add ((h z hz).const_mul 4)).add (h (z+z) (by simp [hz]))

theorem threeLog_antitone {z : ℂ} (hz : z.re = 0) :
    AntitoneOn (threeLog K z) (Set.Ioi 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ hs => (threeLog_hasDerivAt K hz hs).continuousAt.continuousWithinAt
  · exact fun _ hs => (threeLog_hasDerivAt K hz (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro σ hσ
    have hs : 1 < σ := interior_subset hσ
    rw [(threeLog_hasDerivAt K hz hs).deriv]
    have h := neg_logDeriv_three_point K hs hz
    simp only [neg_re] at h
    linarith

noncomputable def threeProd (z : ℂ) (σ : ℝ) : ℝ :=
  ‖dedekindZeta K σ‖^3 * ‖dedekindZeta K (σ+z)‖^4 * ‖dedekindZeta K (σ+(z+z))‖

theorem exp_threeLog {z : ℂ} (hz : z.re = 0) {σ : ℝ} (hs : 1 < σ) :
    Real.exp (threeLog K z σ) = threeProd K z σ := by
  have hp (w : ℂ) (hw : w.re = 0) : 0 < ‖dedekindZeta K (σ+w)‖ :=
    norm_pos_iff.mpr (dedekindZeta_ne_zero K (by simpa [hw]))
  have h₀ : 0 < ‖dedekindZeta K σ‖ := norm_pos_iff.mpr (dedekindZeta_ne_zero K hs)
  rw [threeLog, Real.exp_add, Real.exp_add, ← Nat.cast_ofNat (R := ℝ) (n := 3),
    ← Nat.cast_ofNat (R := ℝ) (n := 4), Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log h₀, Real.exp_log (hp z hz), Real.exp_log (hp (z+z) (by simp [hz]))]
  rfl

theorem threeProd_lower {z : ℂ} (hz : z.re = 0) {σ : ℝ} (hs : 1 < σ) (hσ : σ ≤ 2) :
    Real.exp (threeLog K z 2) ≤ threeProd K z σ := by
  rw [← exp_threeLog K hz hs]
  exact Real.exp_le_exp.mpr (threeLog_antitone K hz hs (by norm_num) hσ)

end FormalDerivativeRiemann.Dedekind
