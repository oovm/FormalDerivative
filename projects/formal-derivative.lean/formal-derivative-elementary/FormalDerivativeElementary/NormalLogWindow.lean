module

public import FormalDerivativeElementary.LogIntervalBudget
public import FormalDerivativeElementary.NormalCumulativeMass
import Mathlib.Tactic

public section

/-! A moving Gaussian window has a unit period budget and loses at most the displacement. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped NNReal

/-- Gaussian mass of the log interval (x, x + b]. -/
@[expose] noncomputable def normalWindow (v : ℝ≥0) (b x : ℝ) : ℝ :=
  normalMass v (x + b) - normalMass v x

theorem normalWindow_nonneg (v : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    0 ≤ normalWindow v b x :=
  sub_nonneg.mpr (normalMass_mono v (le_add_of_nonneg_right hb))

theorem normalWindow_period (v : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) (x : ℝ) (s : Finset ℤ) :
    ∑ k ∈ s, normalWindow v b (x + k*b) ≤ 1 :=
  interval_increment_sum _ (normalMass_mono v) (normalMass_nonneg v) (normalMass_le_one v) hb x s

theorem normalWindow_move {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) (b x y : ℝ) :
    |normalWindow v b x - normalWindow v b y| ≤ |x-y| := by
  have aux (a c : ℝ) (h : a ≤ c) :
      |normalWindow v b c - normalWindow v b a| ≤ |c-a| := by
    have h' := add_le_add_left h b
    unfold normalWindow
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
    constructor
    · linarith only [normalMass_mono v h', normalMass_increment hv h]
    · linarith only [normalMass_mono v h, normalMass_increment hv h']
  rcases le_total y x with h | h
  · exact aux _ _ h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact aux _ _ h

theorem normalWindow_tail (v : ℝ≥0) {b R x : ℝ} (hx : R < |x|) :
    normalWindow v b x ≤ normalMass v (-R + b) + (1 - normalMass v R) := by
  unfold normalWindow
  rcases lt_abs.mp hx with h | h
  · linarith only [normalMass_mono v h.le, normalMass_nonneg v (-R+b), normalMass_le_one v (x+b)]
  · have h' : x + b ≤ -R + b := by linarith only [h]
    linarith only [normalMass_mono v h', normalMass_nonneg v x, normalMass_le_one v R]

end FormalDerivativeElementary
