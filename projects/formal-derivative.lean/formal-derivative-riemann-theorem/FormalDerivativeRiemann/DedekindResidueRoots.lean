import FormalDerivativeRiemann.DedekindWindowThreshold
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind

/-!
# 模 p 的环同态与多项式的不同剩余根
-/

namespace FormalDerivativeRiemann.Dedekind

open Polynomial Ideal NumberField
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def residueHomQuotient (R : Type*) [CommRing R] (p : ℕ) :
    (R →+* ZMod p) ≃ ((R ⧸ Ideal.span {(p:R)}) →+* ZMod p) where
  toFun f := Ideal.Quotient.lift _ f (by
    have h : Ideal.span {(p:R)} ≤ RingHom.ker f :=
      (Ideal.span_singleton_le_iff_mem _).mpr (by
        rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self])
    exact fun x hx => h hx)
  invFun g := g.comp (Ideal.Quotient.mk _)
  left_inv f := by apply RingHom.ext; intro x; rfl
  right_inv g := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    rfl

private theorem polynomial_residue_eval {p : ℕ} [NeZero p] (f : (ZMod p)[X] →+* ZMod p) :
    f = Polynomial.evalRingHom (f X) := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast]
  · simp

noncomputable def residuePolynomialRoots {p : ℕ} [NeZero p] (P : (ZMod p)[X]) :
    (((ZMod p)[X] ⧸ Ideal.span {P}) →+* ZMod p) ≃ {x : ZMod p // P.eval x = 0} where
  toFun f := ⟨f (Ideal.Quotient.mk _ X), by
    have he := DFunLike.congr_fun (polynomial_residue_eval (f.comp (Ideal.Quotient.mk _))) P
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
      (Set.mem_singleton P)), map_zero] at he
    exact he.symm⟩
  invFun x := Ideal.Quotient.lift _ (Polynomial.evalRingHom x.val) (by
    have h : Ideal.span {P} ≤ RingHom.ker (Polynomial.evalRingHom x.val) :=
      (Ideal.span_singleton_le_iff_mem _).mpr x.property
    exact fun y hy => h hy)
  left_inv f := by
    apply Ideal.Quotient.ringHom_ext
    exact (polynomial_residue_eval (f.comp (Ideal.Quotient.mk _))).symm
  right_inv x := by
    apply Subtype.ext
    exact Polynomial.eval_X (x := x.val)

noncomputable def reductionRootEquiv {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ θ.exponent) :
    (𝓞 K →+* ZMod p) ≃ {x : ZMod p //
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).eval x = 0} := by
  let e := NumberField.RingOfIntegers.ZModXQuotSpanEquivQuotSpan hp
  refine (residueHomQuotient (𝓞 K) p).trans (Equiv.trans ?_ (residuePolynomialRoots _))
  exact {
    toFun := fun f => f.comp e.toRingHom
    invFun := fun g => g.comp e.symm.toRingHom
    left_inv := by
      intro f
      apply RingHom.ext
      intro x
      change f (e (e.symm x)) = f x
      rw [e.apply_symm_apply]
    right_inv := by
      intro g
      apply RingHom.ext
      intro x
      change g (e.symm (e x)) = g x
      rw [e.symm_apply_apply] }

end FormalDerivativeRiemann.Dedekind
