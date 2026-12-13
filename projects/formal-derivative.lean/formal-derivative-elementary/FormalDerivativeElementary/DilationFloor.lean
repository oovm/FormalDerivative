module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

public section

/-! A common real dilation stays inside each integer window. Rounding loses at most the reciprocal right endpoint in logarithmic length. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem floor_stretch_mem {n x : ℕ} {a t : ℝ} (hn : 0 < n) (hx : x ≤ 2*n)
    (ht : 1 ≤ t) (ht' : t ≤ 1 + (n:ℝ)^(a-1)/2) :
    ⌊t*x⌋₊ ∈ Icc x (x+⌊(n:ℝ)^a⌋₊) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : (x:ℝ) ≤ 2*n := by exact_mod_cast hx
  have hl : (x:ℝ) ≤ t*x := le_mul_of_one_le_left (Nat.cast_nonneg _) ht
  have hu : t*x ≤ (x:ℝ)+(n:ℝ)^a := by
    have hh := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg x : 0 ≤ (x:ℝ))
    have hh' := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp.le (a-1))
    have he : (n:ℝ)^(a-1) * (2*(n:ℝ)) = 2*(n:ℝ)^a := by
      rw [Real.rpow_sub_one hp.ne']
      field_simp
    rw [he] at hh'
    linarith only [hh,hh']
  refine mem_Icc.mpr ⟨(Nat.le_floor hl),?_⟩
  apply Nat.lt_succ_iff.mp
  apply Nat.floor_lt (le_trans (Nat.cast_nonneg x) hl) |>.mpr
  push_cast
  linarith only [hu,Nat.lt_floor_add_one ((n:ℝ)^a)]

theorem log_ratio_floor_loss {u v : ℕ} {x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : (u:ℝ) ≤ x) (hy : (v:ℝ) ≤ y) (hy' : y < (v:ℝ) + 1) :
    Real.log y - Real.log x ≤ Real.log v - Real.log u + 1/(v:ℝ) := by
  have hp : 0 < (v:ℝ) := by exact_mod_cast hv
  have hy₀ := hp.trans_le hy
  have h := Real.log_le_sub_one_of_pos (div_pos hy₀ hp)
  rw [Real.log_div hy₀.ne' hp.ne',div_sub_one hp.ne'] at h
  have he := div_le_div_of_nonneg_right (show y - v ≤ 1 by linarith only [hy']) hp.le
  linarith only [h,he,Real.log_le_log (Nat.cast_pos.mpr hu) hx]

end FormalDerivativeElementary
