import FormalDerivativeCollatz.CoupledBands

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

/-- Shift by one, then trade j pairs of halvings for j odd steps. -/
theorem shift_trade (hp : OrbitInvariant P) (j n : ℕ) :
    P (4^j*n+1) ↔ P (3^j*n+1) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have h : P (4*(4^j*n)+1) ↔ P (4^j*(3*n)+1) := by
      rw [color_odd hp (show (4*(4^j*n)+1)%2 = 1 by omega),
        show 3*(4*(4^j*n)+1)+1 = 2*(2*(4^j*(3*n)+1)) by ring,
        color_double hp,color_double hp]
    rw [show 4^(j+1)*n = 4*(4^j*n) by ring, h,ih,show 3^j*(3*n) = 3^(j+1)*n by ring]

/-- Read the last bridge backward using the two odd inputs w and (3w+1)/2. -/
theorem return_offset (hp : OrbitInvariant P) {w b : ℕ}
    (he : 9*w+1 = 4*b) : P w ↔ P (b+1) := by
  have ha : w%2 = 1 := by omega
  have hb : ((3*w+1)/2)%2 = 1 := by omega
  rw [color_odd hp ha,show 3*w+1 = 2*((3*w+1)/2) by omega,color_double hp,
    color_odd hp hb,show 3*((3*w+1)/2)+1 = 2*(b+1) by omega,color_double hp]

theorem return_even (hp : OrbitInvariant P) {u w : ℕ} (hu : u%2 = 1)
    (j : ℕ) (he : 9*w+1 = 4*(4^j*(4*u))) :
    P (3^j*u) ↔ P w := by
  have ho : (3^j*u)%2 = 1 := by simp [Nat.mul_mod, Nat.pow_mod, hu]
  rw [return_offset hp he,shift_trade hp,show 3^j*(4*u) = 4*(3^j*u) by ring]
  exact affine_lift hp ho

theorem return_odd (hp : OrbitInvariant P) {u w : ℕ} (hu : u%2 = 1)
    (j : ℕ) (he : 9*w+1 = 4*(4^j*(8*u))) :
    P (9*(4*(3^j*u)+1)) ↔ P w := by
  have ho : (3^j*u)%2 = 1 := by simp [Nat.mul_mod, Nat.pow_mod, hu]
  rw [return_offset hp he,shift_trade hp,show 3^j*(8*u) = 8*(3^j*u) by ring]
  exact first_bridge hp ho

/-- Six consecutive exponents run through the units modulo nine. -/
theorem choose_return {u : ℕ} (hu : u%3 ≠ 0) :
    ∃ j w : ℕ, (j = 3 ∨ j = 4 ∨ j = 5) ∧
      (9*w+1 = 4*(4^j*(4*u)) ∨ 9*w+1 = 4*(4^j*(8*u))) := by
  have h : u%9 = 1 ∨ u%9 = 2 ∨ u%9 = 4 ∨ u%9 = 5 ∨ u%9 = 7 ∨ u%9 = 8 := by omega
  rcases h with h|h|h|h|h|h
  · refine ⟨4,4096*u/9,by decide,.inl ?_⟩
    norm_num
    omega
  · refine ⟨3,2048*u/9,by decide,.inr ?_⟩
    norm_num
    omega
  · refine ⟨3,1024*u/9,by decide,.inl ?_⟩
    norm_num
    omega
  · refine ⟨4,8192*u/9,by decide,.inr ?_⟩
    norm_num
    omega
  · refine ⟨5,16384*u/9,by decide,.inl ?_⟩
    norm_num
    omega
  · refine ⟨5,32768*u/9,by decide,.inr ?_⟩
    norm_num
    omega

end FormalDerivativeCollatz.Coupling
