import FormalDerivativeCollatz.CoupledGainUnit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {L : ℕ}

/-- A single finite comparison on the original odd trajectory, starting
    from any fixed positive length L. The observation may overlap. -/
def FiniteGain (x : ℕ → ℕ) (L : ℕ) : Prop :=
  ∃ j > 0, GainWin x L 0 j

theorem gain_shift (x : ℕ → ℕ) (L i j : ℕ) :
    GainWin (fun t => x (i+t)) L 0 j ↔ GainWin x L i (i+j) := by
  simp only [GainWin,gainDigit,lagLevel,zero_add,add_assoc]

/-- It suffices to win once at each nonunit starting point. There is
    no uniform waiting time and no eventual sign assumption here. -/
theorem integerCollatz_iff_finite_gain (hL : 0 < L) :
    IntegerCollatz ↔ ∀ x a : ℕ → ℕ, (∀ t, 2^a t*x (t+1) = 3*x t+1) →
      (∀ t, Odd (x t)) → 1 < x 0 → FiniteGain x L := by
  rw [integerCollatz_iff_odd]
  constructor
  · intro hall x a h ho hx
    obtain ⟨r,hr⟩ := hall x a h ho
    have hr' : 0 < r := by
      by_contra! hn
      have : r = 0 := by omega
      subst r
      omega
    exact ⟨r,hr',L,le_rfl,gain_unit_wins h ho hx hr hL,fun c hc hc' => by omega⟩
  intro hall x a h ho
  obtain ⟨i,_,hm⟩ := gain_terminal h ho L 0
  refine ⟨i,?_⟩
  by_contra hn
  have hp := Nat.odd_iff.mp (ho i)
  have hs (t : ℕ) : 2^a (i+t)*x (i+(t+1)) = 3*x (i+t)+1 := by rw [← add_assoc,h]
  obtain ⟨j,hj,hw⟩ := hall (fun t => x (i+t)) (fun t => a (i+t)) hs
    (fun t => ho _) (by simp only [add_zero]; omega)
  exact hm (i+j) (by omega) ((gain_shift x L i j).mp hw)

end FormalDerivativeCollatz.Coupling
