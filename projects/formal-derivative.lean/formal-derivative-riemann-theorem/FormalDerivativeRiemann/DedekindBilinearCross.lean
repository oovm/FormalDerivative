import FormalDerivativeRiemann.DedekindBilinearDiagonal

/-! On every sufficiently large square the off-diagonal sum has
negative linear size. This uses the mean of the actual inverse, not RH. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (K : Type*) [Field K] [NumberField K]

theorem bilinear_signed_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |bilinearDiagonal K n + bilinearCross K n| ≤ ε * n := by
  have h := (inversePartial_mean K).norm
  rw [norm_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (half_pos hε)),
    inversePartial_short K (ε/2) (half_pos hε),eventually_ge_atTop 1] with n hn hs h1
  change ‖inversePartial K n / (n:ℂ)‖ < ε/2 at hn
  rw [norm_div,Complex.norm_natCast,div_lt_iff₀ (by exact_mod_cast (show 0 < n from h1))] at hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  have hroot : Real.sqrt n ≤ (n:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by rw [sq]; exact le_mul_of_one_le_right (by positivity) hn1⟩
  have hs' := hs.trans (mul_le_mul_of_nonneg_left hroot (half_pos hε).le)
  have hsum : inverseBilinear K n = 2 * inversePartial K n.sqrt - inversePartial K n := by
    linear_combination inversePartial_sqrt K n
  rw [← Real.norm_eq_abs,← Complex.norm_real,← bilinear_split,hsum]
  exact (norm_sub_le _ _).trans (by linarith only [hn,hs'])

theorem bilinear_opposite_linear {c : ℝ} (hc : c < dedekindZeta_residue K) :
    ∀ᶠ n : ℕ in atTop, c * n < bilinearDiagonal K n ∧ bilinearCross K n < -(c * n) := by
  let ε := (dedekindZeta_residue K - c)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hc)
  have hlim := (normCount_mean K).eventually
    (lt_mem_nhds (show c + ε < dedekindZeta_residue K by unfold ε; linarith))
  filter_upwards [hlim,bilinear_signed_small K he,eventually_ge_atTop 1] with n h hn h1
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from h1)
  have hd := ((lt_div_iff₀ hp).mp h).trans_le (bilinearDiagonal_lower K h1)
  constructor
  · linarith only [hd,mul_pos he hp]
  · linarith only [hd,(abs_le.mp hn).2]

end FormalDerivativeRiemann.Dedekind
