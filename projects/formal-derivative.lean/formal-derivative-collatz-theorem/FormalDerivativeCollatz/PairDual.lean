import FormalDerivativeCollatz.PairSumBounds

/-! A second copy of the same integer inequalities detects adjacent
unit errors. It is evaluated on the same sequence, not a second input. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 650000

def pairBit (u : ℕ → ℕ) (j : ℕ) : ℕ := 8*u (j+1) - 9*u j

def pairAdjacent (u : ℕ → ℕ) (j : ℕ) : ℕ := u j + u (j+1)

def DualPair (u : ℕ → ℕ) : Prop := PairSteps u ∧ PairSteps (pairAdjacent u)

variable {u : ℕ → ℕ}

theorem PairSteps.bit (hu : PairSteps u) (j : ℕ) :
    8*u (j+1) = 9*u j + pairBit u j ∧ pairBit u j ≤ 1 := by
  have := hu j
  unfold pairBit
  omega

theorem PairSteps.adjacent_bit (hu : PairSteps u) (j : ℕ) :
    pairBit (pairAdjacent u) j = pairBit u j + pairBit u (j+1) := by
  have := hu j
  have := hu (j+1)
  unfold pairBit pairAdjacent
  omega

theorem PairSteps.dual_iff (hu : PairSteps u) :
    DualPair u ↔ ∀ j, pairBit u j + pairBit u (j+1) ≤ 1 := by
  constructor
  · intro h j
    rw [← hu.adjacent_bit]
    exact (h.2.bit j).2
  · intro hb
    refine ⟨hu,fun j => ?_⟩
    have := hb j
    have := (hu.bit j).1
    have := (hu.bit (j+1)).1
    unfold pairAdjacent
    omega

theorem paired_dual_iff {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hp : ∀ i, a (2*i) + a (2*i+1) = 3) :
    DualPair (pairHeight x) ↔ ∀ j, a (2*j) + a (2*(j+1)) ≤ 3 := by
  rw [(pairHeight_steps h ho hp).dual_iff]
  have hb (j : ℕ) : pairBit (pairHeight x) j + 1 = a (2*j) := by
    have ht := (shortcut_odd_run (ho (2*j)) (h (2*j)) (ho _)).1
    unfold pairBit
    rw [pairHeight_step h ho hp]
    omega
  exact forall_congr' fun j => by have := hb j; have := hb (j+1); omega

end FormalDerivativeCollatz
