import FormalDerivativeRiemann.DedekindBilinearStep

/-! Signed double sums detect a zero in the strip through the reciprocal at s;
the reciprocal at twice s is in the absolutely convergent region. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem bilinearStep_transform {s : ℂ} (hs : 1 < s.re) :
    s * mellin (bilinearStep K) (-s) =
      2 * (continuedZeta K (2*s))⁻¹ - (continuedZeta K s)⁻¹ := by
  have hs₂ : 1 < (2*s).re := by simp; linarith
  have he : -s / ((↑(1/2:ℝ)) : ℂ) = -(2*s) := by push_cast; ring
  have h₁ := inverseStep_converges K hs
  have h₂ : MellinConvergent (fun t => inverseStep K (t ^ (1/2:ℝ))) (-s) := by
    rw [MellinConvergent.comp_rpow (by norm_num : (1/2:ℝ) ≠ 0),he]
    exact inverseStep_converges K hs₂
  have sub : mellin (bilinearStep K) (-s) =
      mellin (fun t => (2:ℂ) • inverseStep K (t ^ (1/2:ℝ))) (-s) -
      mellin (inverseStep K) (-s) := by
    unfold mellin
    rw [← integral_sub (h₂.const_smul (2:ℂ)) h₁]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [bilinearStep_eq,smul_eq_mul,mul_sub]
  rw [sub,mellin_const_smul,mellin_comp_rpow,he,
    ← inverseStep_mellin_value K hs₂,← inverseStep_mellin_value K hs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2), Complex.real_smul, smul_eq_mul]
  push_cast
  ring

end FormalDerivativeRiemann.Dedekind
