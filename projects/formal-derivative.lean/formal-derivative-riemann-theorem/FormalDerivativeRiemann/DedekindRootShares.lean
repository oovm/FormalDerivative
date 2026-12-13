import FormalDerivativeRiemann.DedekindBandFiniteChoice
import FormalDerivativeElementary.GaloisRootShare

/-! Center the root-count classes by the transitive action on the roots of a single irreducible polynomial. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

variable (K : Type*) [Field K] [NumberField K]

theorem exists_root_model :
    ∃ θ : 𝓞 K, 0 < θ.exponent ∧
      Irreducible (minpoly ℚ (θ:K)) ∧ (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K := by
  obtain ⟨θ,hm,_,hd,he⟩ := exists_primitive_polynomial K
  have heq : minpoly ℤ (θ : K) = minpoly ℤ θ :=
    minpoly.algebraMap_eq (A := ℤ) (B := 𝓞 K) (B' := K)
      (FaithfulSMul.algebraMap_injective _ _) θ
  refine ⟨θ,he,minpoly.irreducible (IsIntegral.of_finite ℚ _),?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe,heq,hm.natDegree_map,hd]

theorem field_root_moments {P : ℚ[X]} (hi : Irreducible P)
    (hd : P.natDegree = Module.finrank ℚ K) :
    (∑ k ∈ range (Module.finrank ℚ K+1), galoisRootShare P k) = 1 ∧
    (∑ k ∈ range (Module.finrank ℚ K+1), (k:ℝ) * galoisRootShare P k) = 1 := by
  simpa only [hd] using galoisRootShare_moments hi

end FormalDerivativeRiemann.Dedekind
