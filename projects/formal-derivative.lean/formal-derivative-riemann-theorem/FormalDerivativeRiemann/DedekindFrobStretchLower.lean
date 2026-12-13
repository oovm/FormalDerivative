import FormalDerivativeRiemann.DedekindFrobStretch

/-! Each stretched interval keeps at least half its prescribed surplus over the exact real logarithmic length. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem stretchedMass_lower (g : K ≃ₐ[ℚ] K) {n x y : ℕ} {b t D : ℝ} (hn : 144 ≤ n)
    (hx : n ≤ 6*x) (hy : n ≤ 6*y) (hxy : x ≤ y) (ht : 1 ≤ t) (hb : 1/2 ≤ b)
    (hd : 1 ≤ D)
    (h : D * (n:ℝ)^(b-1) < placeBand K g ⌊t*y⌋₊ - placeBand K g ⌊t*x⌋₊) :
    (Real.log y - Real.log x) / Module.finrank ℚ K + D * (n:ℝ)^(b-1) / 2 <
      stretchedMass K g t x y := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : 1 ≤ (Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have ha := div_le_div_of_nonneg_right (stretch_log_loss hn hx hy ht hb)
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K))
  rw [add_div] at ha
  have he := div_le_self (show 0 ≤ (n:ℝ)^(b-1)/2 by positivity) hk
  have hf := le_mul_of_one_le_left (Real.rpow_nonneg hp.le (b-1)) hd
  rw [stretchedMass_diff g (by linarith : 0 ≤ t) hxy]
  linarith only [h,ha,he,hf]

end FormalDerivativeRiemann.Dedekind
