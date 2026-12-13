import FormalDerivativeRiemann.DedekindPrimitiveExponent

/-!
# 为每个数域选一个满次数整元
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem exists_full_degree_integer :
    ∃ θ : 𝓞 K, (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have := Algebra.IsAlgebraic.trans ℤ ℚ K
  have ha : IsAlgebraic ℤ x := Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨m,hm,hi⟩ := ha.exists_integral_multiple
  let θ : 𝓞 K := ⟨m • x,hi⟩
  have hp : ℚ⟮(θ : K)⟯ = ⊤ := by
    apply top_unique
    rw [← hx,IntermediateField.adjoin_simple_le_iff]
    have he : (θ : K) / (m:K) = x := by
      change (m • x) / (m:K) = x
      rw [zsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast hm : (m:K) ≠ 0)]
    exact he ▸ (show (θ : K) / (m:K) ∈ ℚ⟮(θ : K)⟯ from
      div_mem (IntermediateField.mem_adjoin_simple_self ℚ _) (intCast_mem _ _))
  rw [Field.primitive_element_iff_minpoly_natDegree_eq,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe,
    (minpoly.monic θ.isIntegral_coe).natDegree_map] at hp
  refine ⟨θ,?_⟩
  have he : minpoly ℤ (θ : K) = minpoly ℤ θ :=
    minpoly.algebraMap_eq (A := ℤ) (B := 𝓞 K) (B' := K)
      (FaithfulSMul.algebraMap_injective _ _) θ
  rwa [← he]

theorem exists_primitive_polynomial :
    ∃ θ : 𝓞 K, (minpoly ℤ θ).Monic ∧ Irreducible (minpoly ℤ θ) ∧
      (minpoly ℤ θ).natDegree = Module.finrank ℚ K ∧ 0 < θ.exponent := by
  obtain ⟨θ,hθ⟩ := exists_full_degree_integer K
  exact ⟨θ,minpoly.monic θ.isIntegral,minpoly.irreducible θ.isIntegral,
    hθ,primitive_exponent_pos θ hθ⟩

end FormalDerivativeRiemann.Dedekind
