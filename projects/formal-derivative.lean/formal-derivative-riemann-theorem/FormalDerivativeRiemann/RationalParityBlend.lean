import FormalDerivativeRiemann.FloorBlendZeros

/-! The two dilations cancel their linear terms and retain the odd part of the floor count. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open FormalDerivativeRiemann.ClassicalZeta

noncomputable def parityDilation (i : Bool) : ℝ := if i then 1 else 1/2

def parityCoeff (i : Bool) : ℂ := if i then 1 else -2

theorem parity_dilation_range (i : Bool) :
    0 < parityDilation i ∧ parityDilation i ≤ 1 := by
  cases i <;> norm_num [parityDilation]

theorem parity_balanced : ∑ i, parityCoeff i * (parityDilation i : ℂ) = 0 := by
  norm_num [Fintype.sum_bool,parityDilation,parityCoeff]

theorem parity_value (t : ℝ) :
    floorBlend parityCoeff parityDilation t =
      (((⌊t⌋₊ : ℝ) - 2 * (⌊t / 2⌋₊ : ℝ) : ℝ) : ℂ) := by
  simp only [floorBlend,Fintype.sum_bool,parityCoeff,parityDilation,
    Bool.false_eq_true,↓reduceIte,one_mul,floorCount,show (1:ℝ)/2*t = t/2 by ring]
  push_cast
  ring

theorem parity_floor_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ (⌊t⌋₊ : ℝ) - 2 * (⌊t / 2⌋₊ : ℝ) := by
  apply sub_nonneg.mpr
  have hl : 2 * ⌊t/2⌋₊ ≤ ⌊t⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ t/2)]
  exact_mod_cast hl

theorem parity_floor_one {t : ℝ} (ht : t ∈ Set.Ioo (1:ℝ) 2) :
    (⌊t⌋₊ : ℝ) - 2 * (⌊t/2⌋₊ : ℝ) = 1 := by
  have hl : ⌊t⌋₊ = 1 := Nat.floor_eq_iff (by linarith [ht.1] : 0 ≤ t) |>.mpr
    ⟨by simpa using ht.1.le, by push_cast; linarith [ht.2]⟩
  rw [hl,Nat.floor_eq_zero.mpr (by linarith [ht.2] : t/2 < 1)]
  norm_num

end FormalDerivativeRiemann.Dedekind
