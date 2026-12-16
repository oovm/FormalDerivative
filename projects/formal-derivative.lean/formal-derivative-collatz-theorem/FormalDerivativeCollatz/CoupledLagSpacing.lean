import FormalDerivativeCollatz.CoupledLagReverse

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- The separation is uniform in the integer being tested. -/
theorem lag_integer_gap {g : ℕ} (hg : 0 < g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℤ, ε ≤ |k - g*binaryAngle| := by
  let y : ℝ := g*binaryAngle
  let r := ⌊y⌋
  have h₀ : (r : ℝ) < y := by
    refine lt_of_le_of_ne (Int.floor_le y) ?_
    intro he
    apply binaryAngle_irrational.ne_rational r g
    push_cast
    rw [eq_div_iff (by positivity),mul_comm]
    exact he.symm
  have h₁ : y < (r:ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨min (y-r) (r+1-y),lt_min (by linarith) (by linarith),?_⟩
  intro k
  change _ ≤ |(k:ℝ) - y|
  rcases le_or_gt k r with hk|hk
  · have hc : (k:ℝ) ≤ r := by exact_mod_cast hk
    apply (min_le_left _ _).trans
    linarith [neg_le_abs ((k:ℝ)-y)]
  have hc : (r:ℝ)+1 ≤ k := by exact_mod_cast (show r+1 ≤ k by omega)
  apply (min_le_right _ _).trans
  linarith [le_abs_self ((k:ℝ)-y)]

theorem lag_spacing_of_resonance (P : ℕ → Prop)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, P d →
      ∃ k : ℤ, 0 < k - d*binaryAngle ∧ k - d*binaryAngle < ε)
    {g : ℕ} (hg : 0 < g) :
    ∀ᶠ d : ℕ in atTop, ¬ (P d ∧ P (d+g)) := by
  obtain ⟨ε,he,hk⟩ := lag_integer_gap hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr ε he)
  filter_upwards [eventually_ge_atTop N] with d hd
  rintro ⟨ha,hb⟩
  obtain ⟨u,hu,hu'⟩ := hN d hd ha
  obtain ⟨v,hv,hv'⟩ := hN (d+g) (by omega) hb
  apply (not_lt_of_ge (hk (v-u)))
  push_cast at hv hv' ⊢
  rw [abs_lt]
  constructor <;> linarith

/-- Even with unrelated witnessing rows, no fixed positive separation
    can occur infinitely often between two reverse lags. -/
theorem lag_reverse_spacing {x a : ℕ → ℕ} (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {g : ℕ} (hg : 0 < g) :
    ∀ᶠ d : ℕ in atTop, ¬ (ReverseLag x d ∧ ReverseLag x (d+g)) := by
  exact lag_spacing_of_resonance _ (fun _ he => lag_reverse_resonance h ho hi he) hg

end FormalDerivativeCollatz.Coupling
