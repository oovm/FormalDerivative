import FormalDerivativeCollatz.CoupledWindowValley

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i d b : ℕ} {ε : ℝ}

/-- Any lower bound at the far endpoint pushes the beginning of
    the whole witnessing segment past the corresponding height scale. -/
theorem window_delay (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hr : dyadLoss (x i) (x (i+d)) = 1)
    (hb : 2^b*x 0 ≤ x (i+d)) : b < i := by
  have hp : 0 < x (i+d) := by have := Nat.odd_iff.mp (ho (i+d)); omega
  obtain ⟨k,_,hk,_⟩ := (lag_loss_nat hp).mp hr
  have he := Nat.le_mul_of_pos_left (x (i+d)) (by positivity : 0 < 2^k)
  by_contra! hi
  have hu := (window_input_height h ho i).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
  omega

/-- A bound at the terminal time and a lower bound at *all* potential
    valley times cannot both hold. No monotonicity of x is used. -/
theorem window_two_scales (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hd : 0 < d)
    (hg : ∀ z : ℤ, 0 < z-d*binaryAngle → ε ≤ z-d*binaryAngle)
    (hr : dyadLoss (x i) (x (i+d)) = 1) (b : ℕ) :
    x (i+d) < 2^b*x 0 ∨ ∃ j, b < i ∧ i < j ∧ j ≤ i+d ∧ ε*x j ≤ d := by
  have hp (j : ℕ) : 0 < x j := by have := Nat.odd_iff.mp (ho j); omega
  by_cases hb : x (i+d) < 2^b*x 0
  · exact Or.inl hb
  obtain ⟨j,h₁,h₂,h₃⟩ := window_valley h hp hd hg hr
  exact Or.inr ⟨j,window_delay h ho hr (le_of_not_gt hb),h₁,h₂,h₃⟩

/-- Compose the same lower growth envelope twice. Its first application
    bounds a time, and only its second application bounds a height. -/
theorem window_iterate (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hd : 0 < d) (he : 0 ≤ ε)
    (hg : ∀ z : ℤ, 0 < z-d*binaryAngle → ε ≤ z-d*binaryAngle)
    (hr : dyadLoss (x i) (x (i+d)) = 1) {f : ℕ → ℕ}
    (hf : ∀ t n, t ≤ n → 2^(f t)*x 0 ≤ x n) :
    ε * ((2:ℝ)^(f (f d)) * x 0) ≤ d := by
  obtain ⟨j,hb,h₁,_,h₃⟩ := (window_two_scales h ho hd hg hr (f d)).resolve_left
    (not_lt_of_ge (hf d (i+d) (by omega)))
  have hh : (2:ℝ)^(f (f d)) * x 0 ≤ x j := by
    exact_mod_cast hf (f d) j (by omega)
  exact (mul_le_mul_of_nonneg_left hh he).trans h₃

end FormalDerivativeCollatz.Coupling
