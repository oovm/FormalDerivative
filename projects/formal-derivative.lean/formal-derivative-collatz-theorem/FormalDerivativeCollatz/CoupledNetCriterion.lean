import FormalDerivativeCollatz.CoupledNetUnit
import FormalDerivativeCollatz.IntegerCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ}

/-- Only the sign of a finite square of integer comparisons is tested. -/
def EventuallyNegativeSquare (x : ℕ → ℕ) : Prop :=
  ∃ B : ℕ, ∀ N ≥ B, netBox x 0 N N N < 0

theorem net_square_repeat (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hn : EventuallyNegativeSquare x) : ¬ Injective x := by
  intro hi
  obtain ⟨D,q,_,hh⟩ := net_escape_linear h ho hi 0
  obtain ⟨B,hB⟩ := hn
  have he := hh (B+D+1) (by omega) (B+D+1) (B+D+1) (by omega)
  exact (hB (B+D+1) (by omega)).not_ge ((Int.natCast_nonneg _).trans he)

theorem net_square_no_cycle (c : PrimitiveCycle) : ¬ EventuallyNegativeSquare c.x := by
  rintro ⟨B,hB⟩
  have he := hB (c.r*B) (Nat.le_mul_of_pos_left _ c.pos)
  rw [net_cycle_multiples] at he
  exact lt_irrefl _ he

/-- A reduction, not a proof that the signed square eventually becomes
    negative. The universal quantifier allows restarting inside a cycle. -/
theorem integerCollatz_iff_negative_square :
    IntegerCollatz ↔ ∀ x a : ℕ → ℕ, (∀ t, 2^a t*x (t+1) = 3*x t+1) →
      (∀ t, Odd (x t)) → 1 < x 0 → EventuallyNegativeSquare x := by
  rw [integerCollatz_iff_odd]
  constructor
  · intro hall x a h ho hx
    obtain ⟨r,hr⟩ := hall x a h ho
    refine ⟨r+1,?_⟩
    intro N hN
    have he := net_hit_negative h ho hx hr (show r ≤ N by omega)
    omega
  intro hall x a h ho
  by_cases hx : 1 < x 0
  · have hn := net_square_repeat h ho (hall x a h ho hx)
    obtain ⟨c,i,hc,_⟩ := primitive_cycle_of_repeat h ho hn
    have he : c.x 0 = 1 := by
      by_contra hh
      have hp := Nat.odd_iff.mp (c.odd 0)
      exact net_square_no_cycle c (hall c.x c.a c.step c.odd (by omega))
    exact ⟨i,by simpa [hc] using he⟩
  have hp := Nat.odd_iff.mp (ho 0)
  exact ⟨0,by omega⟩

end FormalDerivativeCollatz.Coupling
