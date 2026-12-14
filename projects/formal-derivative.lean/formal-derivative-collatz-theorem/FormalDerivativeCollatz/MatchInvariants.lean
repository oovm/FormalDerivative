import FormalDerivativeCollatz.ClockDifference

/-! Inverse input derivatives for two odd orbits, read on the same matching interval. -/
namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false

def inverseInput (a : ℕ → ℕ) (j : ℕ) : ℚ :=
  (2:ℚ) ^ (∑ i ∈ range j, a i) / 3^j

theorem inverseInput_pos (a : ℕ → ℕ) (j : ℕ) : 0 < inverseInput a j := by
  unfold inverseInput
  positivity

theorem inverseInput_succ (a : ℕ → ℕ) (j : ℕ) :
    inverseInput a (j+1) = inverseInput a j * 2^(a j) / 3 := by
  unfold inverseInput
  rw [sum_range_succ, pow_add, pow_succ]
  ring

variable {a b x y : ℕ → ℕ} {u v : ℕ}

theorem inverseInput_step (h : ∀ j, 2^(a j) * x (j+1) = 3*x j+1) (j : ℕ) :
    inverseInput a (j+1) * x (j+1) =
      inverseInput a j * x j + inverseInput a j / 3 := by
  have hh : (2:ℚ)^(a j) * x (j+1) = 3 * (x j : ℚ) + 1 := by exact_mod_cast h j
  rw [inverseInput_succ]
  linear_combination (inverseInput a j / 3) * hh

/-- The ratio and the normalized difference are constant even if the two
prefixes before u have different total division counts. -/
theorem match_invariants (hx : ∀ j, 2^(a j) * x (j+1) = 3*x j+1)
    (hy : ∀ j, 2^(b j) * y (j+1) = 3*y j+1) (huv : u ≤ v)
    (hw : ∀ j, u ≤ j → j < v → a j = b j) :
    inverseInput b v = (inverseInput b u / inverseInput a u) * inverseInput a v ∧
    inverseInput b v * ((y v : ℚ) - x v) = inverseInput b u * ((y u : ℚ) - x u) := by
  induction v, huv using Nat.le_induction with
  | base =>
    exact ⟨(div_mul_cancel₀ _ (inverseInput_pos a u).ne').symm, rfl⟩
  | succ v huv ih =>
    obtain ⟨hr, hd⟩ := ih (fun j h h' => hw j h (by omega))
    have hv := hw v huv (by omega)
    have hr' : inverseInput b (v+1) =
        (inverseInput b u / inverseInput a u) * inverseInput a (v+1) := by
      rw [inverseInput_succ, inverseInput_succ, hv, hr]
      ring
    refine ⟨hr', ?_⟩
    rw [← hd, mul_sub, mul_sub, inverseInput_step hy, hr', mul_assoc,
      inverseInput_step hx, hr]
    ring

/-- Use the later endpoint to estimate the real error while keeping the
same nonzero rational number at both endpoints. -/
theorem match_readout (hx : ∀ j, 2^(a j) * x (j+1) = 3*x j+1)
    (hy : ∀ j, 2^(b j) * y (j+1) = 3*y j+1) (huv : u ≤ v)
    (hw : ∀ j, u ≤ j → j < v → a j = b j) (hne : x u ≠ y u) :
    ∃ X : ℚ, X ≠ 0 ∧
      X = inverseInput b u * ((y u : ℚ) - x u) ∧
      X = inverseInput b v * ((y v : ℚ) - x v) ∧
      X = inverseInput b v * y v -
        (inverseInput b u / inverseInput a u) * (inverseInput a v * x v) := by
  obtain ⟨hr, hd⟩ := match_invariants hx hy huv hw
  refine ⟨_, mul_ne_zero (inverseInput_pos b u).ne'
    (sub_ne_zero.mpr (show (y u : ℚ) ≠ x u by exact_mod_cast Ne.symm hne)), rfl, hd.symm, ?_⟩
  rw [← hd, mul_sub, ← mul_assoc, ← hr]

end FormalDerivativeCollatz
