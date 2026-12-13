module

public import FormalDerivativeElementary.RationalPlaceMass
import Mathlib.Tactic

public section

/-! At every rational prime the selected places account for at most the full local degree, even in the presence of ramification. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Ideal
open scoped Classical

variable {L : Type*} [Field L] [NumberField L]

theorem rationalPlaceMass_mem (p : ℕ) [Fact p.Prime] (g : L ≃ₐ[ℚ] L) :
    rationalPlaceMass L p g ∈ Set.Icc (0:ℝ) 1 := by
  let I := Ideal.span {(p:ℤ)}
  let _ := Fintype.ofFinite (I.primesOver (𝓞 L))
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  unfold rationalPlaceMass
  constructor
  · refine sum_nonneg fun Q _ => ?_
    split <;> positivity
  · trans ∑ Q : I.primesOver (𝓞 L),
      ((Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ : ℕ) : ℝ) / Module.finrank ℚ L
    · refine sum_le_sum fun Q _ => ?_
      split
      · exact le_rfl
      · positivity
    · rw [← Finset.sum_div, ← Nat.cast_sum, Ideal.sum_ramification_inertia_eq_finrank,
        RingOfIntegers.rank, div_self hd]

end FormalDerivativeElementary
