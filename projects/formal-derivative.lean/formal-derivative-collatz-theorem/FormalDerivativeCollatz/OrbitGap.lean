import FormalDerivativeCollatz.GapElimination

/-! The normalized affine error for an actual interval of odd steps. -/
namespace FormalDerivativeCollatz
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

def gapInput (a : ℕ → ℕ) (s n : ℕ) : ℚ :=
  (1/2 : ℚ) ^ (∑ i ∈ range n, a (s+i))

def gapPoint (x : ℕ → ℕ) (s : ℕ) : ℚ := (x s : ℚ) / 3^s

variable {x a : ℕ → ℕ}

theorem gapInput_bounds (ha : ∀ j, 0 < a j) (s n : ℕ) :
    0 < gapInput a s n ∧ gapInput a s n ≤ (1/2 : ℚ)^n := by
  unfold gapInput
  refine ⟨by positivity, pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_⟩
  calc
    n = ∑ _i ∈ range n, (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum (fun i _ => ha (s+i))

private theorem gap_step (hx : ∀ j, 2^a j * x (j+1) = 3*x j+1) (s : ℕ) :
    gapPoint x (s+1) = (1/2 : ℚ)^a s * (gapPoint x s + 1/3^(s+1)) := by
  have he : (2:ℚ)^a s * x (s+1) = 3*(x s : ℚ)+1 := by exact_mod_cast hx s
  unfold gapPoint
  rw [div_pow, one_pow, pow_succ (3:ℚ)]
  field_simp
  linarith

/-- The extra positive term absorbs the offset at the next step. -/
theorem gap_affine_remainder (hx : ∀ j, 2^a j * x (j+1) = 3*x j+1)
    (ha : ∀ j, 0 < a j) (s n : ℕ) :
    |gapPoint x (s+n) - gapInput a s n * gapPoint x s| + 1/3^(s+n)
      ≤ (1/2 : ℚ)^n / 3^s := by
  induction n with
  | zero => simp [gapInput]
  | succ n ih =>
    have hg : gapInput a s (n+1) = (1/2 : ℚ)^a (s+n) * gapInput a s n := by
      rw [gapInput, sum_range_succ, pow_add, mul_comm]
      rfl
    have hb : (1/2 : ℚ)^a (s+n) ≤ 1/2 := by
      simpa using (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2)
        (by norm_num : (1:ℚ)/2 ≤ 1) (show 1 ≤ a (s+n) from ha _))
    rw [← Nat.add_assoc, gap_step hx, hg, mul_assoc, ← mul_sub, abs_mul,
      abs_of_pos (show 0 < (1/2 : ℚ)^a (s+n) by positivity)]
    have hp : 0 < (1:ℚ)/3^(s+n+1) := by positivity
    rw [add_sub_right_comm]
    have hbound := abs_add_le (gapPoint x (s+n) - gapInput a s n * gapPoint x s)
      ((1:ℚ)/3^(s+n+1))
    rw [abs_of_pos hp] at hbound
    have hle := mul_le_mul hb hbound (abs_nonneg _) (by norm_num)
    have he : (3:ℚ) * (1/3^(s+n+1)) = 1/3^(s+n) := by
      rw [pow_succ]; field_simp
    rw [pow_succ (1/2 : ℚ), mul_div_right_comm]
    linarith only [hle,he,ih]

theorem gap_affine_error (hx : ∀ j, 2^a j * x (j+1) = 3*x j+1)
    (ha : ∀ j, 0 < a j) (s n : ℕ) :
    |gapPoint x (s+n) - gapInput a s n * gapPoint x s| ≤ (1/2 : ℚ)^n / 3^s := by
  exact (le_add_of_nonneg_right (by positivity)).trans (gap_affine_remainder hx ha s n)

end FormalDerivativeCollatz
