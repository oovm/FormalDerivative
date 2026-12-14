import FormalDerivativeCollatz.FirstVisitPower
import FormalDerivativeCollatz.PreimageCluster

/-! The complete odd preimage tree has a common binary phase up to an
error controlled by its root alone, independent of its depth. -/

namespace FormalDerivativeCollatz

open Real Function Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem PreimageInterval.phase_loss {y r s n : ℕ}
    (h : PreimageInterval y r s n) (hy : 2 ≤ y) :
    let d := binaryPhase y - r*binaryAngle + s - binaryPhase n
    0 ≤ d ∧ d ≤ 4/(y:ℝ) := by
  have hn : (0:ℝ) < n := by
    have := Nat.odd_iff.mp h.odd
    exact_mod_cast (show 0 < n by omega)
  have hyp : (2:ℝ) ≤ y := by exact_mod_cast hy
  have hy' : (0:ℝ) < y := by linarith
  have hl : (2:ℝ)^s*((y:ℝ)-1) ≤ 3^r*(n:ℝ) := by
    have hw := h.left.trans (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ y)] at hw
    push_cast at hw
    exact hw
  have hu : (3:ℝ)^r*n ≤ 2^s*y := by exact_mod_cast h.right
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₂' : 1/2 ≤ log 2 := by
    have ht := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at ht
    linarith
  let z : ℝ := (2:ℝ)^s*y/(3^r*n)
  have hz : 1 ≤ z := (one_le_div (by positivity)).mpr hu
  have hzu : z ≤ (y:ℝ)/(y-1) := by
    unfold z
    rw [div_le_div_iff₀ (by positivity) (by linarith : 0 < (y:ℝ)-1)]
    calc
      _ = (y:ℝ)*(2^s*((y:ℝ)-1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hy'.le
  have he : binaryPhase y - r*binaryAngle + s - binaryPhase n = log z/log 2 := by
    unfold binaryPhase binaryAngle z
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    field_simp
    ring
  dsimp only
  rw [he]
  refine ⟨div_nonneg (log_nonneg hz) h₂.le,(div_le_iff₀ h₂).mpr ?_⟩
  have ht := log_le_sub_one_of_pos (show 0 < z by linarith)
  have hlt : (y:ℝ)/(y-1)-1 ≤ 2/(y:ℝ) := by
    have hpos : 0 < (y:ℝ)-1 := by linarith
    field_simp
    linarith
  have hle : 2/(y:ℝ) ≤ 4/(y:ℝ)*log 2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hy']
    linarith
  linarith

theorem phase_target_block {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {q : ℕ} (hq : RotationDenominator q) (hh : ∀ i, (2*q)^2 ≤ x i) (θ : ℝ) :
    ∃ i < q, ∃ z : ℤ, 1/(2*(q:ℝ)) < binaryPhase (x i)-θ-z ∧
      binaryPhase (x i)-θ-z < 5/(q:ℝ) := by
  obtain ⟨i,hi,z,hz⟩ := rotation_mesh_hit hq (binaryPhase (x 0)) (θ+5/(2*(q:ℝ)))
  have hp := hq.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hp
  obtain ⟨t,hl,hu⟩ := odd_phase_drift h ho (by omega : 0 < 2*q)
    (fun j _ => hh j) (by omega : i ≤ 2*q)
  have he : (i:ℝ)/((↑(2*q:ℕ):ℝ)^2) ≤ 1/(2*(q:ℝ)) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i ≤ 2*q by omega)) (by positivity)
  have ht := hu.trans he
  refine ⟨i,hi,z-t,?_⟩
  rw [abs_lt] at hz
  push_cast
  rw [show 5/(2*(q:ℝ)) = (5/2)*(q:ℝ)⁻¹ by ring] at hz
  rw [show 1/(2*(q:ℝ)) = (1/2)*(q:ℝ)⁻¹ by ring] at ht ⊢
  simp only [div_eq_mul_inv] at hz ht ⊢
  constructor <;> linarith

theorem PreimageInterval.phase_window {y r s n q : ℕ}
    (h : PreimageInterval y r s n) (hq : 0 < q) (hy : 8*q ≤ y) {z : ℤ}
    (hw : 1/(2*(q:ℝ)) < binaryPhase y - r*binaryAngle - z ∧
      binaryPhase y - r*binaryAngle - z < 5/(q:ℝ)) :
    ∃ w : ℤ, 0 < binaryPhase n - w ∧ binaryPhase n - w < 5/(q:ℝ) := by
  obtain ⟨hl,hu⟩ := h.phase_loss (by omega)
  have hh : (8:ℝ)*q ≤ y := by exact_mod_cast hy
  have hb : 4/(y:ℝ) ≤ 1/(2*(q:ℝ)) := by
    have : 0 < y := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨z+s,?_⟩
  push_cast
  constructor <;> linarith

end FormalDerivativeCollatz
