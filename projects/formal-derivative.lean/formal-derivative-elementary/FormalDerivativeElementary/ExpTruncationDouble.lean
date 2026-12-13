module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

public section

/-! Compare the absolute tail after n terms to the full exponential at double the radius. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Topology

theorem exp_truncation_double (x : ℝ) (n : ℕ) :
    |Real.exp x - ∑ m ∈ range n, x^m / (m.factorial:ℝ)| ≤
      Real.exp (2*|x|) / 2^n := by
  have hs (y : ℝ) : HasSum (fun m : ℕ => y^m / (m.factorial:ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have ht := (hs x).summable.sum_add_tsum_nat_add n
  rw [(hs x).tsum_eq] at ht
  rw [← ht,add_sub_cancel_left,← Real.norm_eq_abs]
  have hu := (hs (2*|x|)).summable.sum_add_tsum_nat_add n
  rw [(hs (2*|x|)).tsum_eq] at hu
  have hb : (∑' m : ℕ, (2*|x|)^(m+n) / ((m+n).factorial:ℝ)) ≤ Real.exp (2*|x|) := by
    rw [← hu]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)
  have h₁ : Summable (fun m : ℕ => ‖x^(m+n) / ((m+n).factorial:ℝ)‖) := by
    simpa only [Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast] using
      (summable_nat_add_iff n).mpr (hs |x|).summable
  have h₂ := (summable_nat_add_iff n).mpr (hs (2*|x|)).summable
  apply (norm_tsum_le_tsum_norm h₁).trans
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^n),← tsum_mul_right]
  refine (Summable.tsum_le_tsum (fun m => ?_) (h₁.mul_right _) h₂).trans hb
  simp only [Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast,mul_pow]
  rw [div_mul_eq_mul_div,mul_comm (|x| ^ (m+n))]
  gcongr
  · norm_num
  · omega

end FormalDerivativeElementary
