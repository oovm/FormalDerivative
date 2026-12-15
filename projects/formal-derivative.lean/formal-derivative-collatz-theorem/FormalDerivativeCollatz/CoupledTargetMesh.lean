import FormalDerivativeCollatz.CoupledRelayFamily
import FormalDerivativeCollatz.RotationMesh

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- The block of allowed ternary exponents is fixed before the target is given. -/
theorem target_mesh {k : ℕ} (hk : RotationDenominator k) (b : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ q a : ℕ, b ≤ q ∧ q < b+k ∧
      0 < a*log 2 - q*log 3 - w ∧ a*log 2 - q*log 3 - w < 5*log 2/k := by
  have h₂ : (0:ℝ) < log 2 := log_pos (by norm_num)
  have h₃ : (0:ℝ) < log 3 := log_pos (by norm_num)
  have hp : (0:ℝ) < k := by exact_mod_cast hk.pos
  obtain ⟨i,hi,z,hz⟩ := rotation_mesh_hit hk (w/log 2+b*binaryAngle) (-3/k)
  unfold binaryAngle at hz
  rw [abs_lt] at hz
  have h₁ := mul_lt_mul_of_pos_right hz.1 h₂
  have h₄ := mul_lt_mul_of_pos_right hz.2 h₂
  have h : 0 < z*log 2 - ((b+i:ℕ):ℝ)*log 3 - w ∧
      z*log 2 - ((b+i:ℕ):ℝ)*log 3 - w < 5*log 2/k := by
    push_cast
    field_simp at h₁ h₄ ⊢
    constructor
    · apply pos_of_mul_pos_left _ hp.le
      linarith only [h₄,h₂]
    · linarith only [h₁]
  have hn : 0 ≤ z := by
    have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) (b+i)) h₃.le
    have hb : (0:ℝ) < z*log 2 := by linarith only [h.1,hw,ha]
    exact_mod_cast (pos_of_mul_pos_left hb h₂.le).le
  refine ⟨b+i,z.toNat,by omega,by omega,?_⟩
  rwa [show (z.toNat:ℝ) = z by exact_mod_cast Int.toNat_of_nonneg hn]

theorem target_mesh_width {k : ℕ} (hk : 5 ≤ k) :
    5*log 2/(k:ℝ) ≤ log 2 ∧ 5*log 2/(k:ℝ) ≤ 5/k := by
  have h : (5:ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left h (log_pos (by norm_num)).le
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end FormalDerivativeCollatz.Coupling
