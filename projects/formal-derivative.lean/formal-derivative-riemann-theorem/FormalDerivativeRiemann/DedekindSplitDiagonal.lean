import FormalDerivativeRiemann.DedekindRatioHeight

/-!
# 一次素理想在有理素数上的实权重，以及同一有理素数的总平方贡献
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def splitWeight (p : ℕ) : ℝ := linearMultiplicity K p * Real.log p

noncomputable def splitTheta (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, splitWeight K p

noncomputable def splitDiagonal (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, (splitWeight K p)^2

theorem degreeOneError_real (n : ℕ) :
    degreeOneError K n = ((splitTheta K n - (n : ℝ) : ℝ) : ℂ) := by
  rw [degreeOneError_rational_sum, splitTheta, ofReal_sub, ofReal_sum, ofReal_natCast]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [splitWeight, ofReal_mul, ofReal_natCast, ofReal_log (Nat.cast_nonneg _), ofReal_natCast]

theorem splitWeight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ splitWeight K p :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_le))

theorem splitWeight_le {p : ℕ} (hp : p.Prime) :
    splitWeight K p ≤ (Module.finrank ℚ K : ℝ) * Real.log p :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (linearMultiplicity_le K hp))
    (Real.log_nonneg (by exact_mod_cast hp.one_le))

theorem splitTheta_le (n : ℕ) :
    splitTheta K n ≤ (Module.finrank ℚ K : ℝ) * (Real.log 4 * n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n : 0 ≤ (n : ℝ))) (Nat.cast_nonneg _))
  rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum]
  exact sum_le_sum fun p hp => splitWeight_le K (Nat.mem_primesLE.mp hp).2

theorem splitDiagonal_le {n : ℕ} (hn : 1 ≤ n) :
    splitDiagonal K n ≤ (Module.finrank ℚ K : ℝ)^2 * Real.log 4 * n * Real.log n := by
  let D : ℝ := Module.finrank ℚ K
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ splitTheta K n * (D * Real.log n) := by
      rw [splitTheta, Finset.sum_mul]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpn,hp'⟩ := Nat.mem_primesLE.mp hp
      rw [sq]
      exact mul_le_mul_of_nonneg_left ((splitWeight_le K hp').trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hp'.pos)
          (Nat.cast_le.mpr hpn)) hD)) (splitWeight_nonneg K hp')
    _ ≤ (D * (Real.log 4 * n)) * (D * Real.log n) :=
      mul_le_mul_of_nonneg_right (splitTheta_le K n) (mul_nonneg hD hl)
    _ = _ := by unfold D; ring

end FormalDerivativeRiemann.Dedekind
