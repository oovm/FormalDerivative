import FormalDerivativeCollatz.CommonStart
import FormalDerivativeCollatz.IntegerCriterion

/-! 实处的偏导倒数级数与二进处的前缀整除共用同一份指数序列。
共同起点须为正整数；允许为每个前缀重选代表会改变原题。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

def DyadicDivergence : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), (∀ i, 0 < a i) → 0 < n → CommonStart a n →
    ¬ Summable (fun r => (prefixSlope a r)⁻¹)

theorem noSummableEscape_iff_dyadic : NoSummableEscape ↔ DyadicDivergence := by
  constructor
  · intro h a n ha _ hd
    obtain ⟨x,_,hx,ho⟩ := (commonStart_iff_orbit ha n).mp hd
    exact h x a hx ho
  · intro h x a hx ho
    have hn : 0 < x 0 := by have := Nat.odd_iff.mp (ho 0); omega
    have ha (i : ℕ) := (shortcut_odd_run (ho i) (hx i) (ho _)).1
    exact h a (x 0) ha hn ((commonStart_iff_orbit ha _).mpr ⟨x,rfl,hx,ho⟩)

theorem integerCollatz_iff_dyadic_and_cycles :
    IntegerCollatz ↔ DyadicDivergence ∧ OnlyUnitCycle := by
  rw [integerCollatz_iff_escape_and_cycles,noSummableEscape_iff_dyadic]

end FormalDerivativeCollatz
