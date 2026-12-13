import FormalDerivativeRiemann.DedekindFrobPermutationPoles

/-! Fix the left abscissa and a sufficiently large height away from every shifted pole before selecting the window. -/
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

theorem shiftedZetaPoles_avoid (K : Type*) [Field K] [NumberField K]
    (f : ℂ → ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, ∀ s ∈ shiftedZetaPoles K, f s ≠ x := by
  have h := (shiftedZetaPoles_countable K).image f
  by_contra! hf
  apply hab.not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  exact h.mono fun x hx => hf x hx

theorem shiftedZetaPoles_rectangle (K : Type*) [Field K] [NumberField K]
    {a σ : ℝ} (ha : -(1/2) < a) (hs : 0 < σ) (H₀ : ℝ) :
    ∃ l ∈ Set.Ioo (-(1/2)) a, ∃ H > H₀, ∀ z ∈ shiftedZetaPoles K,
      z.re ≠ l ∧ z.re ≠ σ ∧ |z.im| ≠ H := by
  obtain ⟨l,hl,hl'⟩ := shiftedZetaPoles_avoid K Complex.re ha
  obtain ⟨H,hH,hH'⟩ := shiftedZetaPoles_avoid K (fun z => |z.im|)
    (show H₀ < H₀+1 by linarith)
  refine ⟨l,hl,H,hH.1,fun z hz => ⟨hl' z hz,?_,hH' z hz⟩⟩
  intro he
  have hp : 0 < z.re := he.symm ▸ hs
  have hn : z ≠ 0 := fun e => by simp [e] at hp
  exact continuedZeta_ne_zero_of_one_le K (s := z+1)
    (by rw [add_re,one_re]; linarith) (by simpa using hn) (hz.2.resolve_left hn)

theorem permutationKernel_rectangle (θ : 𝓞 K) {a σ : ℝ} (ha : -(1/2) < a)
    (hs : 0 < σ) (H₀ : ℝ) :
    ∃ l ∈ Set.Ioo (-(1/2)) a, ∃ H > H₀,
    ∀ (v : ℝ≥0) (b Y : ℝ) (z : ℂ), l ≤ z.re →
      z.re = l ∨ z.re = σ ∨ |z.im| = H → AnalyticAt ℂ (permutationKernel θ v b Y) z := by
  obtain ⟨l,hl,H,hH,h⟩ := shiftedZetaPoles_rectangle K ha hs H₀
  refine ⟨l,hl,H,hH,?_⟩
  intro v b Y z hzl hz
  have hw := hl.1.trans_le hzl
  have hn : ¬ (z = 0 ∨ continuedZeta K (z+1) = 0) := by
    intro hp
    obtain ⟨h₁,h₂,h₃⟩ := h z ⟨hw,hp⟩
    exact hz.elim h₁ (fun e => e.elim h₂ h₃)
  exact permutationKernel_analytic θ v b Y hw (not_or.mp hn).1 (not_or.mp hn).2

end FormalDerivativeRiemann.Dedekind
