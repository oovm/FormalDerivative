import FormalDerivativeCollatz.CoupledTickets
import FormalDerivativeCollatz.BoundaryMass

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

noncomputable def tripleDiff (P : ℕ → Prop) (x : ℕ) : ℝ :=
  orbitBit P x - orbitBit P (3*x)

theorem odd_triple_diff (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) :
    tripleDiff P x = orbitBit P (3*x+1) - orbitBit P (3*x) := by
  rw [tripleDiff, orbitBit_eq_iff.mpr (color_odd hp hx)]

private theorem pair_read (hp : OrbitInvariant P) (k : ℕ) :
    pairJump P k = orbitBit P (3*k+1) - orbitBit P (2*k+1) := by
  rw [pairJump,← hp.odd_bit,oddBit]

theorem pair_four_three (hp : OrbitInvariant P) {k : ℕ} (h : k%4 = 3) :
    pairJump P k = -tripleDiff P (2*k+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, k = 4*t+3 := ⟨k/4,by omega⟩
  rw [pair_read hp,← orbitBit_eq_iff.mpr (color_odd hp (show (4*t+3)%2 = 1 by omega)),
    orbitBit_eq_iff.mpr (times_three_successor hp t),tripleDiff,neg_sub]

theorem pair_four_two (hp : OrbitInvariant P) (t : ℕ) :
    pairJump P (4*t+2) = -tripleDiff P (8*t+5) - tripleDiff P (24*t+15) := by
  rw [pair_read hp,show 3*(4*t+2)+1 = 12*t+7 by omega,
    orbitBit_eq_iff.mpr (seven_mod_twelve hp t), show 2*(4*t+2)+1 = 8*t+5 by omega,
    show 24*t+15 = 3*(8*t+5) by omega]
  unfold tripleDiff
  ring

theorem pair_eight_zero (hp : OrbitInvariant P) (t : ℕ) :
    pairJump P (8*t) = -tripleDiff P (16*t+1) := by
  have h : P (24*t+1) ↔ P (3*(16*t+1)) := by
    calc
      _ ↔ P (18*t+1) := by
        rw [color_odd hp (show (24*t+1)%2 = 1 by omega),
          show 3*(24*t+1)+1 = 2*(2*(18*t+1)) by omega,color_double hp,color_double hp]
      _ ↔ P (72*t+5) := by
        rw [show 72*t+5 = 4*(18*t+1)+1 by omega]
        exact affine_lift hp (by omega)
      _ ↔ _ := by
        rw [color_odd hp (show (3*(16*t+1))%2 = 1 by omega),
          show 3*(3*(16*t+1))+1 = 2*(72*t+5) by omega,color_double hp]
  rw [pair_read hp,show 3*(8*t)+1 = 24*t+1 by omega,orbitBit_eq_iff.mpr h,
    show 2*(8*t)+1 = 16*t+1 by omega,tripleDiff,neg_sub]

theorem pair_eight_one (hp : OrbitInvariant P) (t : ℕ) :
    pairJump P (8*t+1) = 0 := by
  rw [pairJump,show 3*(8*t+1)+1 = 2*(2*(6*t+1)) by omega,hp.double_bit,hp.double_bit,
    show 3*(8*t+1)+2 = 4*(6*t+1)+1 by omega,
    ← orbitBit_eq_iff.mpr (affine_lift hp (show (6*t+1)%2 = 1 by omega)),sub_self]

theorem pair_eight_four (hp : OrbitInvariant P) (t : ℕ) :
    pairJump P (8*t+4) = -tripleDiff P (2*t+1) - pairJump P (4*t+2) := by
  have h : P (24*t+13) ↔ P (3*(2*t+1)) := by
    rw [show 24*t+13 = 4*(3*(2*t+1))+1 by omega]
    exact (affine_lift hp (by omega)).symm
  rw [pairJump, show 3*(8*t+4)+1 = 24*t+13 by omega,orbitBit_eq_iff.mpr h,
    show 3*(8*t+4)+2 = 2*(3*(4*t+2)+1) by omega,hp.double_bit,pair_read hp,
    show 2*(4*t+2)+1 = 4*(2*t+1)+1 by omega,
    ← orbitBit_eq_iff.mpr (affine_lift hp (show (2*t+1)%2 = 1 by omega)),tripleDiff]
  ring

theorem pair_three_two (hp : OrbitInvariant P) (m : ℕ) :
    pairJump P (3*m+2) = -tripleDiff P (4*m+3) := by
  have h : P (3*(4*m+3)) ↔ P (3*(3*m+2)+1) := by
    rw [color_odd hp (show (3*(4*m+3))%2 = 1 by omega),
      show 3*(3*(4*m+3))+1 = 2*(2*(3*(3*m+2)+1)) by omega,color_double hp,color_double hp]
  rw [pair_read hp,← orbitBit_eq_iff.mpr h,show 2*(3*m+2)+1 = 3*(2*m+1)+2 by omega,
    ← hp.odd_bit,oddBit,show 2*(2*m+1)+1 = 4*m+3 by omega,tripleDiff,neg_sub]

theorem pair_three_zero (hp : OrbitInvariant P) {m : ℕ} (h : m%2 = 1) :
    pairJump P (3*m) = -tripleDiff P m - pairJump P (2*m) := by
  rw [pair_read hp,← orbitBit_eq_iff.mpr (color_odd hp (show (3*m)%2 = 1 by omega)),
    show 2*(3*m)+1 = 3*(2*m)+1 by omega,pair_read hp,show 2*(2*m)+1 = 4*m+1 by omega,
    ← orbitBit_eq_iff.mpr (affine_lift hp h),tripleDiff]
  ring

theorem pair_three_one (hp : OrbitInvariant P) {m : ℕ} (h : m%2 = 0) :
    pairJump P (3*m+1) = pairJump P m + tripleDiff P (2*m+1) := by
  rw [pair_read hp,← orbitBit_eq_iff.mpr (color_odd hp (show (3*m+1)%2 = 1 by omega)),
    show 2*(3*m+1)+1 = 3*(2*m+1) by omega,pair_read hp,tripleDiff]
  ring

end FormalDerivativeCollatz.Coupling
