import FormalDerivativeCollatz.CoupledGate

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {P : ℕ → Prop}

/-- Two odd sources are equivalent if their 3x+1 values differ by a power of two. -/
theorem join_odd (hp : OrbitInvariant P) {x y : ℕ} (hx : x%2 = 1) (hy : y%2 = 1)
    (k : ℕ) (he : 3*y+1 = 2^k*(3*x+1)) : P x ↔ P y := by
  rw [color_odd hp hx,color_odd hp hy,he,dyadic_color hp]

theorem affine_lift (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) :
    P x ↔ P (4*x+1) := join_odd hp hx (by omega) 2 (by norm_num; omega)

theorem first_bridge (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) :
    P (9*(4*x+1)) ↔ P (8*x+1) := by
  calc
    P (9*(4*x+1)) ↔ P (9*x+2) :=
      (join_odd hp (by omega) (by omega) 2 (by norm_num; omega)).symm
    _ ↔ P (6*x+1) := by
      rw [color_odd hp (show (6*x+1)%2 = 1 by omega),
        show 3*(6*x+1)+1 = 2*(9*x+2) by omega,color_double hp]
    _ ↔ P (8*x+1) := by
      rw [color_odd hp (show (8*x+1)%2 = 1 by omega),
        show 3*(8*x+1)+1 = 2*(2*(6*x+1)) by omega,color_double hp,color_double hp]

theorem second_bridge (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) :
    P (27*(8*x+1)) ↔ P (64*x+7) := by
  have go (a b d : ℕ) (ha : a%2 = 1) (he : 3*a+1 = 2^d*b) : P a ↔ P b := by
    rw [color_odd hp ha,he,dyadic_color hp]
  have h₁ : P (27*(8*x+1)) ↔ P (243*x+31) := by
    calc
      _ ↔ P (324*x+41) := go _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (486*x+62) := go _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (243*x+31) := by rw [show 486*x+62 = 2*(243*x+31) by omega,color_double hp]
  have h₂ : P (64*x+7) ↔ P (243*x+31) := by
    calc
      _ ↔ P (96*x+11) := go _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (144*x+17) := go _ _ 1 (by omega) (by norm_num; omega)
      _ ↔ P (108*x+13) := go _ _ 2 (by omega) (by norm_num; omega)
      _ ↔ P (81*x+10) := go _ _ 2 (by omega) (by norm_num; omega)
      _ ↔ P (243*x+31) := go _ _ 0 (by omega) (by norm_num; omega)
  exact h₁.trans h₂.symm

theorem last_bridge (hp : OrbitInvariant P) {x : ℕ} (hx : x%2 = 1) :
    P (3*(64*x+7)) ↔ P (3*x) :=
  (join_odd hp (by omega) (by omega) 6 (by norm_num; omega)).symm

end FormalDerivativeCollatz.Coupling
