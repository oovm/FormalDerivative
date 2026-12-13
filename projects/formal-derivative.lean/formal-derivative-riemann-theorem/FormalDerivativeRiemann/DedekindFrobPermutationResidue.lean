import FormalDerivativeRiemann.DedekindFrobPermutationBox
import FormalDerivativeElementary.RectangleResidues

/-! Sum the actual signed multiplicities of the original field inside the fixed rectangle. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal Real

noncomputable def permutationResidue (K : Type*) [Field K] [NumberField K]
    (v : ℝ≥0) (b Y : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then b else
    -((meromorphicOrderAt (continuedZeta K) (z+1)).untop₀ : ℂ) *
      logIntervalFactor b z * Complex.exp (z*Y + (v:ℂ)*z^2/2)

theorem permutationResidue_spec (θ : 𝓞 K) (v : ℝ≥0) {b : ℝ} (hb : 0 < b)
    (Y : ℝ) {z : ℂ} (hz : z ∈ shiftedZetaPoles K) :
    permutationResidue K v b Y z ≠ 0 ∧
    Tendsto (fun w => (w-z)*permutationKernel θ v b Y w) (𝓝[≠] z)
      (𝓝 (permutationResidue K v b Y z)) := by
  by_cases hn : z = 0
  · subst z
    simpa only [permutationResidue,ite_true,sub_zero] using
      And.intro (show (b:ℂ) ≠ 0 by exact_mod_cast hb.ne') (permutationKernel_main θ v b Y)
  have h₀ := hz.2.resolve_left hn
  have hw : 1/2 < (z+1).re := by rw [add_re,one_re]; linarith only [hz.1]
  have ht : (z+1).re < 1 := by
    by_contra! hge
    exact continuedZeta_ne_zero_of_one_le K hge (by simpa using hn) h₀
  obtain ⟨m,_,ho,hm⟩ := permutationKernel_zero θ v hb Y hw ht h₀
  dsimp only at hm
  rw [add_sub_cancel_right] at hm
  simpa [permutationResidue,hn,ho] using hm

theorem permutationKernel_residues (θ : 𝓞 K) (v : ℝ≥0) {b : ℝ} (hb : 0 < b)
    (Y : ℝ) {l σ H : ℝ} (hl : -(1/2) < l) (hσ : l ≤ σ) (hH : 0 ≤ H)
    (hf : ((Set.Icc l σ ×ℂ Set.Icc (-H) H) ∩ shiftedZetaPoles K).Finite)
    (ha : ∀ z : ℂ, l ≤ z.re → z.re = l ∨ z.re = σ ∨ |z.im| = H →
      AnalyticAt ℂ (permutationKernel θ v b Y) z) :
    rectLoop l σ (-H) H (permutationKernel θ v b Y) =
      2 * π * I * ∑ z ∈ hf.toFinset, permutationResidue K v b Y z := by
  apply rectLoop_residues hσ (neg_le_self hH)
  · intro z hz
    obtain ⟨hbox,hp⟩ := hf.mem_toFinset.mp hz
    have hn := (permutationKernel_singular θ v hb Y hp.1).mpr hp.2
    have hx := hbox.1
    have hy := hbox.2
    have hf' : ¬ (z.re = l ∨ z.re = σ ∨ |z.im| = H) := fun he => hn (ha z hx.1 he)
    have heq : |z.im| ≠ H := fun he => hf' (.inr (.inr he))
    exact ⟨⟨hx.1.lt_of_ne (fun h => hf' (.inl h.symm)),
      hx.2.lt_of_ne (fun h => hf' (.inr (.inl h)))⟩, abs_lt.mp ((abs_le.mpr hy).lt_of_ne heq)⟩
  · intro z hz hnot
    have hw := hl.trans_le hz.1.1
    by_contra h
    exact hnot (hf.mem_toFinset.mpr ⟨hz,hw,(permutationKernel_singular θ v hb Y hw).mp h⟩)
  · intro z hz
    exact (permutationResidue_spec θ v hb Y (hf.mem_toFinset.mp hz).2).2

end FormalDerivativeRiemann.Dedekind
