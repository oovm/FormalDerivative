import FormalDerivativeRiemann.DedekindKernelSupport
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# 混合空间上 ζ 核的光滑性

对空间变量和参数联合取实导数。零坐标处用支撑定理，只有原点不在声明范围内。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Ideal Filter Topology
open scoped Classical nonZeroDivisors ContDiff
set_option autoImplicit false
set_option maxHeartbeats 380000

variable {K : Type*} [Field K] [NumberField K] {x : mixedSpace K}

theorem normAtPlace_smooth (w : InfinitePlace K) (hx : normAtPlace w x ≠ 0) :
    ContDiffAt ℝ ∞ (normAtPlace w) x := by
  rcases w.isReal_or_isComplex with hw | hw
  · have he := funext (normAtPlace_apply_of_isReal hw)
    rw [he] at hx ⊢
    apply ContDiffAt.norm ℝ
    · fun_prop
    · exact norm_ne_zero_iff.mp hx
  · have he := funext (normAtPlace_apply_of_isComplex hw)
    rw [he] at hx ⊢
    apply ContDiffAt.norm ℝ
    · fun_prop
    · exact norm_ne_zero_iff.mp hx

theorem archNorm_smooth (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ ∞ mixedEmbedding.norm x := by
  suffices h : ∀ S : Finset (InfinitePlace K),
      ContDiffAt ℝ ∞ (fun y : mixedSpace K => ∏ w ∈ S, (normAtPlace w y) ^ mult w) x from
    h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (𝕜 := ℝ) (n := ∞) (x := x) (c := (1 : ℝ)))
  | @insert w S hw ih =>
    simp only [Finset.prod_insert hw]
    exact ((normAtPlace_smooth w (mixedEmbedding.norm_ne_zero_iff.mp hx w)).pow _).mul ih

theorem archLog_smooth (hx : mixedEmbedding.norm x ≠ 0) : ContDiffAt ℝ ∞ logMap x := by
  apply contDiffAt_pi.mpr
  intro w
  have hn := mixedEmbedding.norm_ne_zero_iff.mp hx w.val
  simp only [logMap_apply]
  exact contDiffAt_const.mul (((normAtPlace_smooth w.val hn).log hn).sub
    (((archNorm_smooth hx).log hx).mul contDiffAt_const))

variable (W : LogWeight K) (J : (Ideal (𝓞 K))⁰)

private theorem smooth_weighted_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {a h : E → ℝ} {z : E → ℂ} (ha : ContDiffAt ℝ ∞ a p)
    (hh : ContDiffAt ℝ ∞ h p) (hp : 0 < h p) (hz : ContDiffAt ℝ ∞ z p) :
    ContDiffAt ℝ ∞ (fun t => (a t : ℂ) * (1 / ((h t : ℂ) ^ z t))) p := by
  have hw := Complex.ofRealCLM.contDiff.contDiffAt.comp p ha
  have hl := Complex.ofRealCLM.contDiff.contDiffAt.comp p (hh.log hp.ne')
  apply (hw.mul (hl.mul hz).neg.cexp).congr_of_eventuallyEq
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  change (a t : ℂ) * (1 / ((h t : ℂ) ^ z t)) =
    (a t : ℂ) * Complex.exp (-((Real.log (h t) : ℂ) * z t))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Ne.symm (ne_of_lt ht))),
    ← Complex.ofReal_log (le_of_lt ht), one_div, Complex.exp_neg]

private theorem archZetaKernel_pos_smooth (s : ℂ) (hn : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : mixedSpace K × ℂ => archZetaKernel W J p.2 p.1) (x,s) := by
  have hpr : ContDiffAt ℝ ∞ (Prod.fst : mixedSpace K × ℂ → mixedSpace K) (x,s) := contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (Prod.snd : mixedSpace K × ℂ → ℂ) (x,s) := contDiffAt_snd
  have hmap := (archLog_smooth hn).comp (x,s) hpr
  have hw := W.smooth.contDiffAt.comp (x,s) hmap
  have hN := (archNorm_smooth hn).comp (x,s) hpr
  have hp : 0 < mixedEmbedding.norm x := lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (Ne.symm hn)
  have hd := Nat.cast_pos (α := ℝ) |>.mpr (absNorm_pos_of_nonZeroDivisors J)
  have h := smooth_weighted_exp hw (hN.div_const (absNorm J.val : ℝ)) (div_pos hp hd) hs
  apply h.congr_of_eventuallyEq
  have hnear : ∀ᶠ p : mixedSpace K × ℂ in 𝓝 (x,s), mixedEmbedding.norm p.1 ≠ 0 :=
    hN.continuousAt.eventually (eventually_ne_nhds hn)
  filter_upwards [hnear] with p hp'
  exact ite_eq_right hp'

theorem archZetaKernel_joint_smooth (s : ℂ) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : mixedSpace K × ℂ => archZetaKernel W J p.2 p.1) (x,s) := by
  by_cases hn : mixedEmbedding.norm x = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [((continuous_fst.continuousAt (x := (x,s))).eventually
      (archZetaKernel_eventually_zero W hx hn))] with p hp
    exact hp J p.2
  exact archZetaKernel_pos_smooth W J s hn

theorem archZetaKernel_smooth (s : ℂ) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (archZetaKernel W J s) x :=
  (archZetaKernel_joint_smooth W J s hx).comp x (contDiffAt_id.prodMk contDiffAt_const)

end FormalDerivativeRiemann.Dedekind
