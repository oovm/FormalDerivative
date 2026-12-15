import FormalDerivativeCollatz.CoupledRelayGrid

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem grid_tail (R : ℕ) (hR : 1 ≤ R) :
    joinError (512*R) ≤ 1/(4*(2:ℝ)^(9*R)) := by
  have a : (31/32:ℝ)^32 ≤ 3/8 := by norm_num
  have b : (31/32:ℝ)^512 * 2^9 ≤ 1/8192 := by
    rw [show 512 = 32*16 by decide,pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a 16)
      (by norm_num : (0:ℝ) ≤ 2^9)).trans (by norm_num)
  have c := (pow_le_pow_left₀ (by positivity) b R).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hR)
  rw [mul_pow,← pow_mul,← pow_mul,pow_one] at c
  unfold joinError
  rw [le_div_iff₀ (by positivity)]
  linarith only [c]

theorem grid_budget {R n : ℕ} (hr : 1 ≤ R) (hn : 32^(512*R) ≤ n) :
    2*(2/(n:ℝ))+joinError (512*R) < 1/((2:ℝ)^(9*R)+1) ∧
    2*(2/(n:ℝ))+joinError (512*R) < log 3 := by
  have he : (2:ℕ)^(4+9*R) ≤ n := by
    refine le_trans ?_ hn
    rw [show (32:ℕ) = 2^5 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h : 16*(2:ℝ)^(9*R) ≤ n := by
    rw [pow_add] at he
    norm_num at he
    exact_mod_cast he
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h
  have hm : 2*(2/(n:ℝ)) ≤ 1/(4*(2:ℝ)^(9*R)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hn' (by positivity)]
    linarith only [h]
  have h₂ : (1:ℝ) < 2^(9*R) := one_lt_pow₀ (by norm_num) (by omega)
  have h₃ := add_le_add hm (grid_tail R hr)
  rw [← add_div] at h₃
  refine ⟨h₃.trans_lt ?_,h₃.trans_lt ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3⁻¹)
    rw [log_inv] at hl
    apply lt_trans _ (show (1:ℝ)/2 < log 3 by linarith only [hl])
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h₂]

end FormalDerivativeCollatz.Coupling
