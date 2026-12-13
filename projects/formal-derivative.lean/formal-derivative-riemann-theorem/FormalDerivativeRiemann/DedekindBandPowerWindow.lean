import FormalDerivativeRiemann.DedekindBandGrowth

/-! A strict exponent gap absorbs all individual primes in a window, including the extra step at first passage. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Asymptotics

theorem bandGrowth_power {F : ℕ → ℝ} {d : ℕ} (hg : bandGrowth F d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, n ≤ 6*i → i ≤ j → j ≤ 2*n →
      j ≤ i+⌊(n:ℝ)^a⌋₊+1 → F j - F i ≤ (n:ℝ)^(b-1) := by
  have h := ((isLittleO_log_rpow_atTop (sub_pos.mpr hab)).const_mul_left (24*(d:ℝ))).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1),eventually_ge_atTop 2] with n hb hn
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have hl := Real.log_nonneg hn₁
  have hl' := Real.log_nonneg (show 1 ≤ 2*(n:ℝ) by linarith)
  change ‖24*(d:ℝ)*Real.log n‖ ≤ 1 * ‖(n:ℝ)^(b-a)‖ at hb
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at hb
  have hh : Real.log (2*(n:ℝ)) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) hn']
  intro i j hi hij hj hw
  have hj' : ((j-i:ℕ):ℝ) ≤ (⌊(n:ℝ)^a⌋₊:ℝ)+1 := by
    exact_mod_cast (show j-i ≤ ⌊(n:ℝ)^a⌋₊+1 by omega)
  have hlen : ((j-i:ℕ):ℝ) ≤ 2*(n:ℝ)^a := by
    linarith only [hj', Nat.floor_le (Real.rpow_nonneg hp.le a), Real.one_le_rpow hn₁ ha]
  refine (hg hn hi hij hj).trans ?_
  rw [Real.rpow_sub_one hp.ne', ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  have hprod := mul_le_mul hlen (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 6*(d:ℝ)))
    (by positivity) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le a)
  rw [← Real.rpow_add hp,sub_add_cancel] at hm
  linarith only [hprod,hm]

end FormalDerivativeRiemann.Dedekind
