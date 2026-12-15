import FormalDerivativeCollatz.CoupledWitnessCount
import FormalDerivativeCollatz.PrefixStability
import FormalDerivativeCollatz.FirstMissingLevel

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

/-- At odd x the center 8x+1 is between two points of the color of x. -/
def Octave (P : ℕ → Prop) (x : ℕ) : Prop := P x ∧ ¬ P (8*x+1)

theorem octave_isolated (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) :
    Octave P x ↔ IsolatedOpposite P (4*x) := by
  rw [Octave,IsolatedOpposite,show 4*x = 2*(2*x) by omega,color_double hp,
    color_double hp,show 2*(2*(2*x))+1 = 8*x+1 by omega,
    show 2*(2*x)+1 = 4*x+1 by omega,← affine_lift hp hx]
  tauto

theorem octave_miss {x : ℕ} (hx : x%2 = 1) :
    Octave HitsOne x ↔ IsolatedMiss (4*x) := octave_isolated hit_invariant hx

theorem outward_isolated_choice (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1)
    (hw : Outward P x) : IsolatedOpposite P (4*x) ∨ IsolatedOpposite P (8*x) := by
  by_cases h : P (8*x+1)
  · right
    have ha : P (8*x) := by
      rw [show 8*x = 2*(2*(2*x)) by omega,color_double hp,color_double hp,color_double hp]
      exact hw.1
    refine ⟨ha,fun hh => hw.2 ?_,h⟩
    have he := shift_trade hp 2 x
    norm_num at he
    apply (color_odd hp (show (3*x)%2 = 1 by omega)).mpr
    rw [show 3*(3*x)+1 = 9*x+1 by omega,← he,show 16*x+1 = 2*(8*x)+1 by omega]
    exact hh
  · exact .inl ((octave_isolated hp hx).mp ⟨hw.1,h⟩)

/-- The two possible images are disjoint modulo four, so the inverse
    comparison of counts needs no multiplicity factor. -/
theorem octave_to_outward (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1)
    (hr : Octave P x) : Outward P (4*x+1) ∨ Outward P (12*x+3) := by
  by_cases h : P (3*(4*x+1))
  · right
    refine ⟨by rwa [show 12*x+3 = 3*(4*x+1) by omega],?_⟩
    rw [show 3*(12*x+3) = 9*(4*x+1) by omega,first_bridge hp hx]
    exact hr.2
  · exact .inl ⟨(affine_lift hp hx).mp hr.1,h⟩

end FormalDerivativeCollatz.Coupling
