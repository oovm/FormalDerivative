import FormalDerivativeSchanuel.GraphPartials
import Mathlib.RingTheory.Derivation.Lie

/-! The conjugate partial need not commute on the whole ambient
field. It commutes on the algebraic closure of the graph generators,
which is exactly where the mixed second derivative is evaluated. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def reflected (D : Derivation ℤ ℂ ℂ) : Derivation ℤ ℂ ℂ :=
  DerivationExtension.Ext.transportDeriv Complex.conjAe.toRingEquiv D

theorem reflected_apply (D : Derivation ℤ ℂ ℂ) (x : ℂ) :
    reflected D x = conj (D (conj x)) := rfl

theorem mixed_graph_zero (D : Derivation ℤ ℂ ℂ) {S : Set ℂ}
    (hbar : ∀ s ∈ S, D (conj s) = 0) (hdir : ∀ s ∈ S, D s = 0 ∨ D s = 1)
    {x : ℂ} (hx : x ∈ graphClosure S) :
    D (conj x) = 0 ∧ reflected D (D x) = 0 := by
  have h0 : ∀ s ∈ S, reflected D s = 0 :=
    fun s hs => by rw [reflected_apply,hbar s hs,map_zero]
  have h1 := kills_graphClosure (reflected D) h0 hx
  have h2 : ⁅D,reflected D⁆ x = 0 := by
    refine kills_graphClosure _ (fun s hs => ?_) hx
    rw [Derivation.commutator_apply,h0 s hs,map_zero]
    rcases hdir s hs with h|h <;> simp [h]
  rw [Derivation.commutator_apply,h1,map_zero,zero_sub,neg_eq_zero] at h2
  rw [reflected_apply] at h1
  exact ⟨(map_eq_zero_iff _ (starRingEnd ℂ).injective).mp h1,h2⟩

theorem mixed_normSq (D : Derivation ℤ ℂ ℂ) {S : Set ℂ}
    (hbar : ∀ s ∈ S, D (conj s) = 0) (hdir : ∀ s ∈ S, D s = 0 ∨ D s = 1)
    {x : ℂ} (hx : x ∈ graphClosure S) :
    reflected D (D (x * conj x)) = (Complex.normSq (D x) : ℂ) := by
  obtain ⟨hz,hm⟩ := mixed_graph_zero D hbar hdir hx
  rw [Derivation.leibniz,hz,smul_zero,zero_add,smul_eq_mul,Derivation.leibniz,
    hm,smul_zero,zero_add,smul_eq_mul,reflected_apply,Complex.conj_conj,Complex.mul_conj]

end FormalDerivativeSchanuel.GraphHermitian
