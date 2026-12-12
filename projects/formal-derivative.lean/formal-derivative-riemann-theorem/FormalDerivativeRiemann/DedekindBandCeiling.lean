import FormalDerivativeRiemann.DedekindReadoutBand

/-!
# 三点正性也限制了统一矩形上界所能给出的带宽
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

private theorem vertical_distance (t : ℝ) :
    ‖(2:ℂ) + (t:ℂ)*I - 1‖ = Real.sqrt (1+t^2) := by
  rw [← Real.sqrt_sq (norm_nonneg ((2:ℂ) + (t:ℂ)*I - 1)), ← Complex.normSq_eq_norm_sq]
  congr 1
  simp [Complex.normSq_apply]
  ring

theorem heightBox_bound_floor {T M : ℝ} (hT : 0 ≤ T)
    (h : ∀ z ∈ heightBox (2*T), ‖regularZeta K z‖ ≤ M) :
    (1+T^2)^2 * Real.sqrt (1+4*T^2) ≤ M^8 := by
  let z := (T:ℂ)*I
  have ha : ‖regularZeta K 2‖ ≤ M := h 2 (by
    norm_num [heightBox,hT])
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have hb : ‖regularZeta K (2+z)‖ ≤ M := h _ (by
    norm_num [heightBox,z]
    <;> constructor <;> linarith)
  have hc : ‖regularZeta K (2+(z+z))‖ ≤ M := h _ (by
    norm_num [heightBox,z]
    <;> constructor <;> linarith)
  have hx : z+z = ((↑(2*T):ℂ)*I) := by dsimp [z]; push_cast; ring
  have hd : ‖(2:ℂ)+(z+z)-1‖ = Real.sqrt (1+4*T^2) := by
    rw [hx, vertical_distance, show (2*T)^2 = 4*T^2 by ring]
  have ht := regular_three_lower K (by norm_num : (1:ℝ) < 2) (show z.re = 0 by simp [z])
  have he : ‖(2:ℂ)+z-1‖^4 = (1+T^2)^2 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, vertical_distance T, Real.sq_sqrt (by positivity)]
  rw [ofReal_ofNat, hd, he, show (2:ℝ)-1 = 1 by norm_num, one_pow, one_mul] at ht
  exact ht.trans (calc
    _ ≤ M^3 * M^4 * M := by gcongr
    _ = M^8 := by ring)

theorem residueBandWidth_ceiling {T M : ℝ} (hT : 0 ≤ T)
    (h : ∀ z ∈ heightBox (2*T), ‖regularZeta K z‖ ≤ M) :
    residueBandWidth K M * ((1+T^2)^2 * Real.sqrt (1+4*T^2)) ≤ 1/32 := by
  have hk := h 1 (by norm_num [heightBox,hT])
  rw [regularZeta_one, norm_real, Real.norm_of_nonneg (dedekindZeta_residue_pos K).le] at hk
  have hp := (dedekindZeta_residue_pos K).trans_le hk
  calc
    _ ≤ residueBandWidth K M * M^8 :=
      mul_le_mul_of_nonneg_left (heightBox_bound_floor K hT h) (residueBandWidth_pos K hp).le
    _ ≤ ((dedekindZeta_residue K)^5 / (32*M^13)) * M^8 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ (M^5 / (32*M^13)) * M^8 := by
      have := dedekindZeta_residue_pos K
      gcongr
    _ = 1/32 := by field_simp

theorem residueBandWidth_le_one_div_32 {T M : ℝ} (hT : 0 ≤ T)
    (h : ∀ z ∈ heightBox (2*T), ‖regularZeta K z‖ ≤ M) :
    residueBandWidth K M ≤ 1/32 := by
  have hk := h 1 (by norm_num [heightBox,hT])
  rw [regularZeta_one, norm_real, Real.norm_of_nonneg (dedekindZeta_residue_pos K).le] at hk
  have hp := (dedekindZeta_residue_pos K).trans_le hk
  have ha : 1 ≤ (1+T^2)^2 := one_le_pow₀ (by nlinarith)
  have hb : 1 ≤ Real.sqrt (1+4*T^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact (le_mul_of_one_le_right (residueBandWidth_pos K hp).le
    (one_le_mul_of_one_le_of_one_le ha hb)).trans (residueBandWidth_ceiling K hT h)

end FormalDerivativeRiemann.Dedekind
