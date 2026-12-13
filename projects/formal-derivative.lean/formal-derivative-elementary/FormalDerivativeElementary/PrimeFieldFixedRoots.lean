module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

public section

/-! Recover prime-field roots as fixed points of the permutation on any injective list of all reduced roots. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [CharP E p]

theorem primeField_fixed_iff (x : E) :
    x ^ p = x ↔ ∃ a : ZMod p, ZMod.castHom (dvd_refl p) E a = x := by
  rw [← Subfield.mem_bot_iff_pow_eq_self E p, ← ZMod.fieldRange_castHom_eq_bot p]
  rfl

theorem primeField_fixed_roots {ι : Type*} (σ : ι → ι) (r : ι → E)
    (hr : Function.Injective r) (hf : ∀ i, r (σ i) = r i ^ p)
    (P : (ZMod p)[X])
    (hs : ∀ x : E, (P.map (ZMod.castHom (dvd_refl p) E)).eval x = 0 ↔ ∃ i, r i = x) :
    Nat.card {x : ZMod p // P.eval x = 0} = Nat.card {i : ι // σ i = i} := by
  let f := ZMod.castHom (dvd_refl p) E
  have hroot (x : ZMod p) : P.eval x = 0 ↔ ∃ i, r i = f x := by
    rw [← hs, Polynomial.eval_map_apply, ← map_eq_zero_iff f f.injective]
  have hfix (i : ι) : σ i = i ↔ ∃ x : ZMod p, f x = r i := by
    rw [← hr.eq_iff, hf, primeField_fixed_iff]
  choose g hg using fun x : {x : ZMod p // P.eval x = 0} => (hroot x.val).mp x.property
  let φ : {x : ZMod p // P.eval x = 0} → {i : ι // σ i = i} :=
    fun x => ⟨g x,(hfix _).mpr ⟨x.val,(hg x).symm⟩⟩
  refine Nat.card_congr (Equiv.ofBijective φ ⟨?_,?_⟩)
  · intro x y he
    have he' : g x = g y := congrArg Subtype.val he
    exact Subtype.ext (f.injective ((hg x).symm.trans ((congrArg r he').trans (hg y))))
  · intro i
    obtain ⟨x,hx⟩ := (hfix i.val).mp i.property
    let y : {x : ZMod p // P.eval x = 0} := ⟨x,(hroot x).mpr ⟨i.val,hx.symm⟩⟩
    exact ⟨y,Subtype.ext (hr ((hg y).trans hx))⟩

end FormalDerivativeElementary
