import FormalDerivativeRiemann.DedekindThetaReciprocity
import FormalDerivativeRiemann.DedekindComplexResidue

/-! The zero-mode constant is forced by the residue of the original ideal series. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def thetaConstant : ℂ :=
  completionFactor K 1 * (dedekindZeta_residue K : ℂ)

theorem thetaConstant_ne_zero : thetaConstant K ≠ 0 :=
  mul_ne_zero (completionFactor_ne_zero K (by simp))
    (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))

theorem completedZeta_residue :
    Tendsto (fun z : ℂ => (z-1) * completedZeta K z) (𝓝[≠] 1) (𝓝 (thetaConstant K)) := by
  have hf := (completionFactor_differentiable K (s := 1) (by simp)).continuousAt
  refine ((hf.tendsto.mono_left nhdsWithin_le_nhds).mul (continuedZeta_residue K)).congr' ?_
  filter_upwards with z
  rw [completedZeta, mul_left_comm]

variable {K} {c : ℂ}

theorem thetaReciprocity.constant_eq (h : thetaReciprocity K c) : c = thetaConstant K := by
  have hp : Tendsto (fun z : ℂ => (z-1) * h.pair.Λ z) (𝓝[≠] 1) (𝓝 c) := by
    have hh := h.pair.Λ_residue_k
    change Tendsto (fun z : ℂ => (z - ((1 : ℝ) : ℂ)) • h.pair.Λ z)
      (𝓝[≠] ((1 : ℝ) : ℂ)) (𝓝 ((1 : ℂ) • c)) at hh
    simpa only [ofReal_one, one_smul, smul_eq_mul, one_mul] using hh
  apply tendsto_nhds_unique (hp.comp realApproachOne)
  refine ((completedZeta_residue K).comp realApproachOne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hs : 1 < (x : ℂ).re := hx
  have hm := (h.pair.hasMellin (s := (x : ℂ)) (show h.pair.k < (x : ℂ).re from hx)).2
  change mellin (fun t => idealTheta K t + c - c) (x : ℂ) = h.pair.Λ x at hm
  simp only [add_sub_cancel_right] at hm
  simp only [Function.comp_apply]
  rw [← hm]
  exact congrArg (((x : ℂ) - 1) * ·) (idealArchProfile_mellin K hs).symm

theorem thetaReciprocity_exists_iff :
    (∃ c : ℂ, thetaReciprocity K c) ↔ thetaReciprocity K (thetaConstant K) := by
  constructor
  · rintro ⟨c,h⟩
    exact h.constant_eq ▸ h
  · exact fun h => ⟨_,h⟩

end FormalDerivativeRiemann.Dedekind
