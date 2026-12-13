module

public import FormalDerivativeElementary.RootUnramified
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic

public section

/-! Sum local degrees at unramified primes realizing an exact automorphism and transport that sum by conjugation. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Ideal
open scoped Classical Pointwise

variable {L : Type*} [Field L] [NumberField L]

local notation "AutQ" => (L ≃ₐ[ℚ] L)

@[expose] noncomputable def rationalPlaceMass (L : Type*) [Field L] [NumberField L]
    (p : ℕ) [Fact p.Prime] (g : L ≃ₐ[ℚ] L) : ℝ :=
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  let _ := Fintype.ofFinite ((Ideal.span {(p:ℤ)}).primesOver (𝓞 L))
  ∑ Q : (Ideal.span {(p:ℤ)}).primesOver (𝓞 L),
    if Q.val.ramificationIdx ℤ = 1 ∧ IsArithFrobAt ℤ g Q.val then
      ((Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ : ℕ) : ℝ) / Module.finrank ℚ L
    else 0

theorem rationalPlaceMass_conj (p : ℕ) [Fact p.Prime] {g h : AutQ} (hc : IsConj g h) :
    rationalPlaceMass L p g = rationalPlaceMass L p h := by
  obtain ⟨t,rfl⟩ := isConj_iff.mp hc
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  let I := Ideal.span {(p:ℤ)}
  let _ := Fintype.ofFinite (I.primesOver (𝓞 L))
  unfold rationalPlaceMass
  refine Fintype.sum_equiv (MulAction.toPerm t : Equiv.Perm (I.primesOver (𝓞 L))) _ _ ?_
  intro Q
  have he : IsArithFrobAt ℤ g Q.val ↔ IsArithFrobAt ℤ (t * g * t⁻¹) (t • Q.val) := by
    refine ⟨fun H => IsArithFrobAt.conj H t,fun H => ?_⟩
    simpa [mul_assoc] using IsArithFrobAt.conj H t⁻¹
  have hval : ((MulAction.toPerm t : Equiv.Perm (I.primesOver (𝓞 L))) Q).val =
      t • Q.val := rfl
  simp only [hval,ramificationIdx_smul,inertiaDeg_smul,he]

end FormalDerivativeElementary
