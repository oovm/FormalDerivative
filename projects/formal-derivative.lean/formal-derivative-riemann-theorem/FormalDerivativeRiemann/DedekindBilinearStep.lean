import FormalDerivativeRiemann.DedekindInverseTransform

/-! The square-root cutoff commutes with taking the natural floor.
This relates the finite bilinear ideal count to two dilations of one step function. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem floor_sqrt_cutoff {x : ℝ} (hx : 0 ≤ x) :
    ⌊Real.sqrt x⌋₊ = Nat.sqrt ⌊x⌋₊ := by
  apply le_antisymm
  · rw [Nat.le_sqrt, Nat.le_floor_iff hx, ← sq, Nat.cast_pow, ← Real.le_sqrt (by positivity) hx]
    exact Nat.floor_le (Real.sqrt_nonneg x)
  · rw [Nat.le_floor_iff (Real.sqrt_nonneg x), Real.le_sqrt (by positivity) hx, ← Nat.cast_pow,
      ← Nat.le_floor_iff hx, sq, ← Nat.le_sqrt]

noncomputable def bilinearStep (x : ℝ) := inverseBilinear K ⌊x⌋₊

theorem bilinearStep_eq (x : ℝ) :
    bilinearStep K x = 2 * inverseStep K (x ^ (1/2:ℝ)) - inverseStep K x := by
  rw [← Real.sqrt_eq_rpow]
  by_cases h : 0 ≤ x
  · simp only [bilinearStep,inverseStep,floor_sqrt_cutoff h]
    linear_combination inversePartial_sqrt K ⌊x⌋₊
  · have hx := le_of_not_ge h
    rw [Real.sqrt_eq_zero_of_nonpos hx]
    simp [bilinearStep,inverseStep,inverseBilinear,inversePartial,Nat.floor_of_nonpos hx]

end FormalDerivativeRiemann.Dedekind
