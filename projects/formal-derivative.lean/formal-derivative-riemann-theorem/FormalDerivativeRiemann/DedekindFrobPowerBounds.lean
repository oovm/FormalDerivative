import FormalDerivativeRiemann.DedekindFrobSampleChoice
import FormalDerivativeElementary.PowerMeshFit
import FormalDerivativeElementary.PowerScoreBudget
import FormalDerivativeElementary.PowerTestBound

/-! Derive the scalar input inequalities uniformly for powers of any integer base. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- All elementary size estimates are uniform in the base once it is
a nontrivial power and above the explicit exponent threshold. -/
theorem log_power_rounding_bounds {q n B J d : ℕ} (hq : 1 < q) (hn : 0 < n)
    (hB : B = q^n) (hJ : 101 ≤ J) (hb : 1000*(J+1) ≤ B) :
    32 ≤ (B:ℝ) ∧ (B:ℝ) ≤ (B:ℝ)^J ∧ 1/2 ≤ Real.log q ∧
    2*Real.log q < (B:ℝ)^J ∧ (n:ℝ) ≤ B ∧ Real.log q / d ≤ (B:ℝ) := by
  have hp : (32:ℝ) ≤ B := by exact_mod_cast (show 32 ≤ B by omega)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hqB : (q:ℝ) ≤ B := by
    have hle := Nat.pow_le_pow_right (by omega : 0 < q) hn
    exact_mod_cast (show q ≤ B by rw [hB]; simpa using hle)
  have hl : 1/2 ≤ Real.log q := by
    have hle := Real.log_le_log (by norm_num : (0:ℝ) < 2) hq'
    have ha := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at ha
    linarith
  have hL := (Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < q)).trans
    (show (q:ℝ) - 1 ≤ B by linarith)
  have hm : (B:ℝ)^2 ≤ (B:ℝ)^J :=
    pow_le_pow_right₀ (by linarith) (by omega)
  refine ⟨hp,by nlinarith only [hm,hp],hl,by nlinarith only [hL,hm,hp],?_,?_⟩
  · have hpow : n < q^n := by
      have hq2 : 2 ≤ q := by omega
      exact (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_left hq2 n)
    exact_mod_cast (show n ≤ B by rw [hB]; exact hpow.le)
  · by_cases hd : d = 0
    · simp [hd]
    exact (div_le_self (by linarith only [hl]) (by exact_mod_cast (show 1 ≤ d by omega))).trans hL

end FormalDerivativeRiemann.Dedekind
