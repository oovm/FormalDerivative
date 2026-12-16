import FormalDerivativeCollatz.CoupledLagSpacing

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- No restriction on the trailing bits. The position and the number
    of removed bits may be different at each lag. -/
def PrefixLag (x : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ i k : ℕ, 0 < k ∧ x i / 2^k = x (i+d)

theorem lag_prefix_smaller {v w k : ℕ} (hw : 0 < w) (hk : 0 < k)
    (he : v / 2^k = w) : w < v := by
  have hl := (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^k)).mp he.ge
  have ht : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  exact lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left ht hw) hl

/-- The cost of allowing all trailing bits is at most two divided by
    the later odd input, regardless of the number of removed bits. -/
theorem lag_prefix_width {v w k : ℕ} (hw : 0 < w) (he : v / 2^k = w) :
    0 ≤ binaryPhase v - binaryPhase w - k ∧
      binaryPhase v - binaryPhase w - k < 2/(w:ℝ) := by
  have ht : 0 < (2:ℕ)^k := by positivity
  have hl := (Nat.le_div_iff_mul_le ht).mp he.ge
  have hu := (Nat.div_lt_iff_lt_mul ht).mp (show v / 2^k < w+1 by omega)
  rw [mul_comm] at hl hu
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hl
  have hm : binaryPhase (2^k*w) ≤ binaryPhase v :=
    le_of_not_gt (fun h => hl.not_gt ((lag_binary_lt hv (by positivity)).mp h))
  have hn := (lag_binary_lt hv (show 0 < 2^k*(w+1) by positivity)).mpr hu
  rw [lag_binary_scaled hw] at hm
  rw [lag_binary_scaled (by omega)] at hn
  refine ⟨by linarith,?_⟩
  have hs : binaryPhase (w+1) - binaryPhase w ≤ 2/(w:ℝ) := by
    have h₂ : 1/2 ≤ log 2 := by
      have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at this
      linarith
    have hh : 0 < log 2 := by linarith
    unfold binaryPhase
    rw [← sub_div,← log_div (by positivity) (by positivity),div_le_iff₀ hh]
    have hu' := log_le_sub_one_of_pos (by positivity : 0 < ((↑(w+1 : ℕ) : ℝ)/w))
    refine hu'.trans ?_
    push_cast
    field_simp
    linarith
  linarith

end FormalDerivativeCollatz.Coupling
