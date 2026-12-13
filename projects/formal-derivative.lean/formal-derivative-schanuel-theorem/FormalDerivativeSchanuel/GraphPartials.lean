import FormalDerivativeSchanuel.DerivationExtension
import FormalDerivativeSchanuel.RatFuncDerivation
import FormalDerivativeSchanuel.AxTrdeg
import Mathlib.Analysis.Complex.Basic

/-! A partial direction of a putative low-rank complex graph. We
use the algebraic closure of the actual coordinates, without imposing
an analytic chain rule on a field derivation. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable abbrev graphClosure (S : Set ℂ) : Set ℂ := (matroid ℚ ℂ).closure S

theorem mem_graphClosure {S : Set ℂ} {x : ℂ} :
    x ∈ graphClosure S ↔ IsAlgebraic (Algebra.adjoin ℚ S) x := by
  rw [graphClosure,matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]

theorem kills_graphClosure (D : Derivation ℤ ℂ ℂ) {S : Set ℂ}
    (hk : ∀ s ∈ S, D s = 0) {x : ℂ} (hx : x ∈ graphClosure S) : D x = 0 := by
  let L := IntermediateField.adjoin ℚ S
  have hq (q : ℚ) : D (algebraMap ℚ ℂ q) = 0 := by
    change D (q:ℂ) = 0
    rw [Rat.cast_def, div_eq_mul_inv, Derivation.leibniz,
      Derivation.leibniz_inv,D.map_intCast,D.map_natCast,smul_zero,smul_zero,smul_zero,add_zero]
  let d := DerivationExtension.derivationOfKills D hq
  have hL (y : L) : D (algebraMap L ℂ y) = 0 :=
    AxTrdeg.deriv_eq_zero_of_kills_adjoin d hk y.val y.property
  exact AxTrdeg.deriv_eq_zero_of_isAlgebraic (DerivationExtension.derivationOfKills D hL)
    (IntermediateField.isAlgebraic_adjoin_iff.mpr (mem_graphClosure.mp hx))

private def overInt {F E : Type*} [Field F] [Field E] [Algebra F E]
    (d : Derivation F E E) : Derivation ℤ E E := d.restrictScalars ℤ

theorem exists_graph_partial {S : Set ℂ} {x : ℂ} (hx : x ∉ graphClosure S) :
    ∃ D : Derivation ℤ ℂ ℂ, D x = 1 ∧ ∀ y ∈ S, D y = 0 := by
  let L := IntermediateField.adjoin ℚ S
  have ht : Transcendental L x :=
    fun h => hx (mem_graphClosure.mpr (IntermediateField.isAlgebraic_adjoin_iff.mp h))
  let e := RatFunc.algEquivOfTranscendental x ht
  let d := DerivationExtension.Ext.transportDeriv e.symm.toRingEquiv
    (overInt RatFuncDeriv.ratFuncDerivation)
  obtain ⟨D,hD⟩ := DerivationExtension.Ext.exists_derivation_extension_z (K := ℂ) d
  refine ⟨D,?_,fun y hy => ?_⟩
  · have h := hD (e RatFunc.X)
    have hd : d (e RatFunc.X) = e (RatFuncDeriv.ratFuncDerivation (e.symm (e RatFunc.X))) := rfl
    rw [hd] at h
    rw [AlgEquiv.symm_apply_apply,RatFuncDeriv.ratFuncDerivation_X,map_one] at h
    rw [map_one] at h
    exact (RatFunc.algEquivOfTranscendental_X x ht) ▸ h
  · let a : L := ⟨y,IntermediateField.subset_adjoin ℚ _ hy⟩
    have h := hD (algebraMap L _ a)
    change D y = ↑(e (RatFuncDeriv.ratFuncDerivation (e.symm (algebraMap L _ a)))) at h
    rw [AlgEquiv.commutes,RatFunc.algebraMap_eq_C,RatFuncDeriv.ratFuncDerivation_C,map_zero] at h
    exact h

end FormalDerivativeSchanuel.GraphHermitian
