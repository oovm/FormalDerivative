import FormalDerivativeCollatz.FirstReturn
import FormalDerivativeCollatz.OddDeterminism
import FormalDerivativeCollatz.OrdinaryEquivalence
import FormalDerivativeCollatz.EscapeCriterion

/-!
# 整数原题的两个独立任务

每个正整数在标准迭代中到达 1，当且仅当每条真实奇数轨道的偏导倒数
级数都发散，且所有互异奇数周期都从 1 出发。两个右侧条件仍待证明。
-/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

def NoSummableEscape : Prop :=
  ∀ x a : ℕ → ℕ, (∀ i, 2 ^ a i * x (i+1) = 3*x i+1) →
    (∀ i, Odd (x i)) → ¬ Summable (fun r => (prefixSlope a r)⁻¹)

def OnlyUnitCycle : Prop := ∀ c : PrimitiveCycle, c.x 0 = 1

theorem integerCollatz_iff_escape_and_cycles :
    IntegerCollatz ↔ NoSummableEscape ∧ OnlyUnitCycle := by
  rw [integerCollatz_iff_odd]
  constructor
  · intro hall
    constructor
    · intro x a h ho hs
      obtain ⟨r,hr⟩ := hall x a h ho
      have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
      have he := hi (hr.trans (odd_hit_persists h ho hr 1).symm)
      omega
    · intro c
      obtain ⟨i,hi⟩ := hall c.x c.a c.step c.odd
      exact c.start_eq_one_of_hit hi
  · rintro ⟨hs,hc⟩ x a h ho
    have hn : ¬ Injective x := fun hi => hs x a h ho (inverse_slope_summable h ho hi)
    obtain ⟨c,i,hx,_⟩ := primitive_cycle_of_repeat h ho hn
    have hh := hc c
    rw [hx] at hh
    exact ⟨i,hh⟩

end FormalDerivativeCollatz
