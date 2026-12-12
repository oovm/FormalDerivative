import FormalDerivativeRiemann.DedekindIteratedDefect
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# 对数单位格上的光滑权重

用有界支撑函数的格平移和归一化。每个邻域只需有限项，因而归一化保持光滑。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Topology
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def logPeriod (f : logSpace K → ℝ) (x : logSpace K) : ℝ :=
  ∑' l : unitLattice K, f (l.val + x)

variable {K} {f : logSpace K → ℝ}

theorem logTranslate_local (hf : Bornology.IsBounded (Function.support f)) (x : logSpace K) :
    ∃ S : Finset (unitLattice K), ∀ᶠ y in 𝓝 x, ∀ l : unitLattice K, l ∉ S → f (l.val + y) = 0 := by
  obtain ⟨R, hR⟩ := hf.exists_norm_le
  let A := {l : unitLattice K | ‖l.val‖ ≤ R + (‖x‖ + 1)}
  have hA : A.Finite := by
    apply Set.Finite.of_finite_image (f := fun l : unitLattice K => l.val)
      _ Subtype.val_injective.injOn
    apply (unitLattice_inter_ball_finite K (R + (‖x‖ + 1))).subset
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l.property, mem_closedBall_zero_iff.mpr hl⟩
  refine ⟨hA.toFinset, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy l hl
  by_contra hne
  apply hl
  rw [Set.Finite.mem_toFinset]
  have h₁ := hR (l.val + y) hne
  have h₂ : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have h₃ := norm_sub_le (l.val + y) y
  rw [add_sub_cancel_right] at h₃
  have h₄ := norm_add_le (y - x) x
  rw [sub_add_cancel] at h₄
  change ‖l.val‖ ≤ _
  linarith

theorem logTranslate_summable (hf : Bornology.IsBounded (Function.support f)) (x : logSpace K) :
    Summable (fun l : unitLattice K => f (l.val + x)) := by
  obtain ⟨S, hS⟩ := logTranslate_local hf x
  exact summable_of_ne_finset_zero (s := S) hS.self_of_nhds

theorem logPeriod_contDiff (hf : Bornology.IsBounded (Function.support f))
    (hd : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (logPeriod K f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S, hS⟩ := logTranslate_local hf x
  have hfin : ContDiff ℝ ∞ (fun y => ∑ l ∈ S, f (l.val + y)) :=
    ContDiff.sum fun l _ => hd.comp (contDiff_const.add contDiff_id)
  apply hfin.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hS] with y hy
  exact tsum_eq_sum hy

theorem logPeriod_translate (f : logSpace K → ℝ) (x : logSpace K) (a : unitLattice K) :
    logPeriod K f (a.val + x) = logPeriod K f x := by
  unfold logPeriod
  refine Eq.trans ?_ ((Equiv.addRight a).tsum_eq (fun l : unitLattice K => f (l.val + x)))
  apply tsum_congr
  intro l
  change f (l.val + (a.val + x)) = f ((l.val + a.val) + x)
  rw [add_assoc]

/-- The weight is compactly supported in the log directions; the radial variable is free. -/
structure LogWeight (K : Type*) [Field K] [NumberField K] where
  val : logSpace K → ℝ
  smooth : ContDiff ℝ ∞ val
  bounded : Bornology.IsBounded (Function.support val)
  nonneg : ∀ x, 0 ≤ val x
  partition : ∀ x, HasSum (fun l : unitLattice K => val (l.val + x)) 1

set_option backward.isDefEq.respectTransparency.types false in
theorem logWeight_nonempty (K : Type*) [Field K] [NumberField K] : Nonempty (LogWeight K) := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded B).subset_ball 0
  obtain ⟨b, hb, hd, hr⟩ := (Metric.isOpen_ball (x := (0 : logSpace K)) (ε := R)).exists_contDiff_support_eq (n := ⊤)
  have hbd : Bornology.IsBounded (Function.support b) := hb.symm ▸ Metric.isBounded_ball
  have hnn (x : logSpace K) : 0 ≤ b x := (hr ⟨x, rfl⟩).1
  have hp (x : logSpace K) : 0 < logPeriod K b x := by
    obtain ⟨⟨e, he⟩, hx, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain B x
    let l : unitLattice K := ⟨e, by rwa [← Module.Basis.ofZLatticeBasis_span ℝ (unitLattice K)]⟩
    have hne : l.val + x ∈ Function.support b := by rw [hb]; exact hR hx
    exact (logTranslate_summable hbd x).tsum_pos (fun i => hnn _) l
      ((hnn _).lt_of_ne (Ne.symm hne))
  refine ⟨⟨fun x => b x / logPeriod K b x, hd.div (logPeriod_contDiff hbd hd)
    (fun x => (hp x).ne'), hbd.subset ?_, fun x => div_nonneg (hnn x) (hp x).le, ?_⟩⟩
  · intro x hx
    exact fun h => hx (by simp [h])
  · intro x
    have h : HasSum (fun l : unitLattice K => b (l.val + x)) (logPeriod K b x) :=
      (logTranslate_summable hbd x).hasSum
    simpa only [logPeriod_translate, div_self (hp x).ne'] using h.div_const (logPeriod K b x)

end FormalDerivativeRiemann.Dedekind
