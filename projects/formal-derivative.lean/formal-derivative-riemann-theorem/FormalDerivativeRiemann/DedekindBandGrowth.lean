import FormalDerivativeRiemann.DedekindBandJump

/-! The logarithmic main term is nondecreasing for both actual choices of prime multiplicity. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

def bandGrowth (F : ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ ⦃n i j : ℕ⦄, 2 ≤ n → n ≤ 6*i → i ≤ j → j ≤ 2*n →
    F j - F i ≤ ((j-i:ℕ):ℝ) * (6 * d * Real.log (2*(n:ℝ)) / n)

variable (K : Type*) [Field K] [NumberField K]

theorem primeBand_growth : bandGrowth (primeBandError K) (Module.finrank ℚ K) := by
  intro n i j hn hi hij hj
  have hp : 0 < i := by omega
  have hl := Real.log_nonneg (show (1:ℝ) ≤ (j:ℝ)/i from
    (one_le_div (by positivity : (0:ℝ) < i)).mpr (by exact_mod_cast hij))
  rw [primeBand_formula K hp hij]
  refine (sub_le_self _ hl).trans ?_
  exact bandPrime_sum hn hi hj (linearMultiplicity K) (fun _ h => linearMultiplicity_le K h)

theorem complementBand_growth : bandGrowth (complementBand K) (Module.finrank ℚ K) := by
  intro n i j hn hi hij hj
  have hp : 0 < i := by omega
  have hl := Real.log_nonneg (show (1:ℝ) ≤ (j:ℝ)/i from
    (one_le_div (by positivity : (0:ℝ) < i)).mpr (by exact_mod_cast hij))
  have hd : 1 ≤ (Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  rw [complementBand_formula K hp hij]
  refine (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hd) hl)).trans ?_
  exact bandPrime_sum hn hi hj (fun p => Module.finrank ℚ K - linearMultiplicity K p)
    (fun _ _ => Nat.sub_le _ _)

end FormalDerivativeRiemann.Dedekind
