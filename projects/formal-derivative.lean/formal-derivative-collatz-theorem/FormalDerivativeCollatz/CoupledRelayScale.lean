import FormalDerivativeCollatz.CoupledRelaySeparation

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The physical scale may be specified before selecting the conflicting pairs. -/
def gridOrder (X : ℕ) := Nat.log 2 X / 5127

structure RelayGrid (X R n : ℕ) (u : ℕ → ℕ) : Prop where
  positive : 1 ≤ R
  center : 32^(512*R) ≤ n
  cuts : ∀ q ≤ R, PhaseCut n q (gridTime R q) (u q)
  size : ∀ q ≤ R, X < u q ∧ u q+1 ≤ 4000000*X
  floor : 2^(7*R)*32^(1024*R) ≤ X

theorem grid_scale {X R : ℕ} (he : R = gridOrder X) (hx : 0 < X) :
    2^(7*R)*32^(1024*R) ≤ X := by
  rw [show (32:ℕ) = 2^5 by decide,← pow_mul,← pow_add,show 7*R+5*(1024*R) = R*5127 by omega]
  refine le_trans ?_ (Nat.pow_log_le_self 2 hx.ne')
  subst R
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

theorem grid_at_scale {x X R : ℕ} (hx : x%2 = 1) (ho : Octave HitsOne x)
    (hr : x ≤ R) (hX : 2^(7*R)*32^(1024*R) ≤ X) :
    ∃ n u, RelayGrid X R n u := by
  let M := X/2^(7*R)
  have hm : 32^(1024*R) ≤ M :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hmx : x ≤ M := by
    have h : 1024*R < 32^(1024*R) := Nat.lt_pow_self (by decide)
    omega
  obtain ⟨n,hl,hu,u,hc⟩ := grid_cuts hx ho hmx R
  have hn : 32^(512*R) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by omega : 512*R ≤ 1024*R)).trans (by omega)
  refine ⟨n,u,⟨by omega,hn,hc,?_,hX⟩⟩
  intro q hq
  obtain ⟨ha,hb⟩ := grid_interval (hc q hq)
  have h₁ : X < 2^(7*R)*(M+1) := Nat.lt_mul_div_succ X (by positivity)
  have h₂ : 2^(7*R)*M ≤ X := Nat.mul_div_le X _
  have h₃ := Nat.mul_le_mul_left (2^(7*R)) (show 2*(M+1) ≤ n by omega)
  have h₄ := Nat.mul_le_mul_left (2^(7*R)) (show n+2 ≤ 4000000*M by omega)
  constructor <;> linarith only [ha,hb,h₁,h₂,h₃,h₄]

theorem failure_grids (hf : ¬IntegerCollatz) :
    ∀ᶠ X : ℕ in atTop, ∃ n u, RelayGrid X (gridOrder X) n u := by
  rw [collatz_iff_octave] at hf
  push Not at hf
  obtain ⟨x,hx,ha,hb⟩ := hf
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(x*5127))] with X hX
  have h : x ≤ gridOrder X :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_log_of_pow_le (by decide) hX)
  exact grid_at_scale hx ⟨ha,hb⟩ h (grid_scale rfl (lt_of_lt_of_le (by positivity) hX))

end FormalDerivativeCollatz.Coupling
