module

public import FormalDerivativeElementary.DilationFloor
import Mathlib.Tactic

public section

/-! Absorb rounding in half of a single level gap, uniformly over all positive dilations at least one. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem reciprocal_le_half_power {n v : ℕ} {b : ℝ} (hn : 144 ≤ n)
    (hv : n ≤ 6*v) (hb : 1/2 ≤ b) :
    1/(v:ℝ) ≤ (n:ℝ)^(b-1)/2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hn' : (144:ℝ) ≤ n := by exact_mod_cast hn
  have hv' : (n:ℝ) ≤ 6*v := by exact_mod_cast hv
  have hs : 12 ≤ (n:ℝ)^b := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n:ℝ)) hb)
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  calc
    _ ≤ 6 / (n:ℝ) := by rw [div_le_div_iff₀ hq hp]; linarith
    _ ≤ _ := by
      rw [Real.rpow_sub_one hp.ne']
      field_simp
      linarith

theorem stretch_log_loss {n x y : ℕ} {t b : ℝ} (hn : 144 ≤ n)
    (hx : n ≤ 6*x) (hy : n ≤ 6*y) (ht : 1 ≤ t) (hb : 1/2 ≤ b) :
    Real.log y - Real.log x ≤
      Real.log ⌊t*y⌋₊ - Real.log ⌊t*x⌋₊ + (n:ℝ)^(b-1)/2 := by
  have hp : 0 < t := by linarith
  have h₁ : x ≤ ⌊t*x⌋₊ := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) ht)
  have h₂ : y ≤ ⌊t*y⌋₊ := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) ht)
  have hx' : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hy' : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have h := log_ratio_floor_loss (u := ⌊t*x⌋₊) (v := ⌊t*y⌋₊) (by omega) (by omega)
    (Nat.floor_le (mul_nonneg hp.le hx'.le)) (Nat.floor_le (mul_nonneg hp.le hy'.le))
    (Nat.lt_floor_add_one _)
  rw [Real.log_mul hp.ne' hy'.ne', Real.log_mul hp.ne' hx'.ne',add_sub_add_left_eq_sub] at h
  exact h.trans (add_le_add_right (reciprocal_le_half_power hn (by omega) hb) _)

end FormalDerivativeElementary
