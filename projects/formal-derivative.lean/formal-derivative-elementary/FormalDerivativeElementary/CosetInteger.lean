module
public import FormalDerivativeElementary.ConjugateReduction
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

public section
/-! Enumerate the conjugates of an integral generator of the fixed field
inside a specified Galois extension, using left cosets even for nonnormal H. -/
namespace FormalDerivativeElementary
open NumberField Polynomial IntermediateField MulAction
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {L : Type*} [Field L] [NumberField L]
local notation "G" => (L ≃ₐ[ℚ] L)
variable (H : Subgroup (L ≃ₐ[ℚ] L))
local notation "K" => (IntermediateField.fixedField (F := ℚ) (E := L) H)
variable (θ : 𝓞 (IntermediateField.fixedField H))

theorem coset_generator_eq (u v : G)
    (hd : (minpoly ℚ (θ : K)).natDegree = Module.finrank ℚ K) :
    (QuotientGroup.mk u : G ⧸ H) = QuotientGroup.mk v ↔
      u ((θ : K) : L) = v ((θ : K) : L) := by
  rw [QuotientGroup.eq]
  have hmem (σ : G) : σ ∈ H ↔ ∀ x : K, σ (x : L) = (x : L) := by
    conv_lhs => rw [← IntermediateField.fixingSubgroup_fixedField H,
      IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x,hx⟩⟩
  rw [hmem]
  constructor
  · intro h
    exact (u.symm_apply_eq.mp (h θ)).symm
  · intro h
    have hy : ℚ⟮(θ : K)⟯ = ⊤ :=
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mpr hd
    let i := (IntermediateField.fixedField H).val
    let f := u.toAlgHom.comp i
    let g := v.toAlgHom.comp i
    have he : f = g := by
      have hal : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (IsIntegral.of_finite ℚ (θ : K)).isAlgebraic, hy]
        rfl
      exact AlgHom.ext_of_adjoin_eq_top hal (fun _ hx => hx ▸ h)
    intro x
    exact u.symm_apply_eq.mpr (congrArg (fun z : K →ₐ[ℚ] L => z x) he).symm

noncomputable def cosetInteger (x : G ⧸ H) : 𝓞 L :=
  ⟨x.out ((θ : K) : L), θ.isIntegral_coe.map ((x.out.toAlgHom.comp
    (IntermediateField.fixedField H).val).restrictScalars ℤ)⟩

variable (hd : (minpoly ℚ (θ : IntermediateField.fixedField H)).natDegree =
  Module.finrank ℚ (IntermediateField.fixedField H))

include hd in
theorem cosetInteger_injective : Function.Injective (cosetInteger H θ) := by
  intro x y he
  have h := (coset_generator_eq H θ x.out y.out hd).mpr
    (congrArg (fun z : 𝓞 L => (z : L)) he)
  simpa only [QuotientGroup.out_eq'] using h

include hd in
theorem cosetInteger_action (g : G) (x : G ⧸ H) :
    cosetInteger H θ (g • x) =
      galRestrict ℤ ℚ L (𝓞 L) g (cosetInteger H θ x) := by
  apply Subtype.ext
  refine Eq.trans ?_ (algebraMap_galRestrict_apply ℤ g (cosetInteger H θ x)).symm
  apply (coset_generator_eq H θ (g • x).out (g * x.out) hd).mp
  rw [QuotientGroup.out_eq']
  exact (MulAction.Quotient.mk_smul_out H g x).symm

theorem cosetInteger_eval (x : G ⧸ H) :
    ((minpoly ℤ θ).map (Int.castRingHom (𝓞 L))).eval (cosetInteger H θ x) = 0 := by
  let i := (x.out.toAlgHom.comp (IntermediateField.fixedField H).val).toRingHom
  let f := algebraMap (𝓞 L) L
  let j := i.comp (algebraMap (𝓞 K) K)
  have hj : f (cosetInteger H θ x) = j θ := rfl
  apply (show Function.Injective f from FaithfulSMul.algebraMap_injective _ _)
  rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hj,
    show f.comp (Int.castRingHom (𝓞 L)) = j.comp (algebraMap ℤ (𝓞 K)) from Subsingleton.elim _ _,
    ← Polynomial.map_map, Polynomial.eval_map_apply, eval_map_algebraMap, minpoly.aeval, map_zero]

include hd in
theorem coset_fixed_count [IsGalois ℚ L] {p : ℕ} [Fact p.Prime]
    (hp : separationNorm (cosetInteger H θ) < p)
    {E : Type*} [Field E] [CharP E p] (π : 𝓞 L →+* E) (g : G)
    (hf : ∀ y : 𝓞 L, π (galRestrict ℤ ℚ L (𝓞 L) g y) = π y ^ p) :
    Nat.card {x : ZMod p // ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).eval x = 0} =
      Nat.card (fixedBy (G ⧸ H) g) := by
  have hm := minpoly.monic (IsIntegral.of_finite ℤ θ)
  refine primeField_fixed_of_degree (fun x : G ⧸ H => g • x) (fun x => π (cosetInteger H θ x))
    (integral_reduction_injective _ (cosetInteger_injective H θ hd) hp π)
    (fun x => ?_) _ (hm.map _) ?_ ?_
  · rw [cosetInteger_action H θ hd, hf]
  · have hm' : minpoly ℤ (θ : K) = minpoly ℤ θ :=
      minpoly.algebraMap_eq (A := ℤ) (B := 𝓞 K) (B' := K)
        (FaithfulSMul.algebraMap_injective _ _) θ
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe, hm',
      hm.natDegree_map, IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField, Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hd
    exact (hm.natDegree_map _).le.trans hd.le
  · intro x
    have he := congrArg π (cosetInteger_eval H θ x)
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map] at he
    rw [Polynomial.map_map, show (ZMod.castHom (dvd_refl p) E).comp (Int.castRingHom (ZMod p)) =
        π.comp (Int.castRingHom (𝓞 L)) from Subsingleton.elim _ _]
    exact he

end FormalDerivativeElementary
