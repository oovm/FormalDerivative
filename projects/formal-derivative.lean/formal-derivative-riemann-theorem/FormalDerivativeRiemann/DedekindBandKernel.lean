import FormalDerivativeRiemann.DedekindBandBuffer

/-! Use a continuous power buffer only on the Mellin tail. The step function is exactly the real Euler error, including its integral endpoints. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory
variable (K : Type*) [Field K] [NumberField K]

theorem primeError_ofReal (n : ℕ) : ((primeError K n).re : ℂ) = primeError K n := by
  have he : primeError K n = (((∑ j ∈ Icc 1 n, ‖normMangoldt K j‖) - (n:ℝ) : ℝ) : ℂ) := by
    rw [primeError_eq,ofReal_sub,ofReal_sum,ofReal_natCast]
    simp_rw [normMangoldt_real]
  rw [he,ofReal_re]

noncomputable def primeBandKernel (a C t : ℝ) : ℝ := C * t^a - (primeStep K t).re

theorem primeBandKernel_exact (a C t : ℝ) :
    (primeBandKernel K a C t : ℂ) + primeStep K t = ((C * t^a : ℝ) : ℂ) := by
  rw [primeBandKernel,ofReal_sub,primeStep,primeError_ofReal,sub_add_cancel]

theorem primeBandKernel_nonneg {a : ℝ} (ha : 1/2 < a) (ha' : a ≤ 1)
    (h : ¬ bandSurplus (primeBandError K) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → 0 ≤ primeBandKernel K a C t := by
  obtain ⟨C,hC,hb⟩ := primeError_upper_all K ha ha' h
  refine ⟨C,hC,fun t ht => sub_nonneg.mpr ?_⟩
  exact (hb ⌊t⌋₊).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans ht))
      (by linarith : 0 ≤ a)) hC)

theorem primeBandKernel_local {a : ℝ} (ha : 0 ≤ a) (C : ℝ) :
    LocallyIntegrableOn (primeBandKernel K a C) (Set.Ioi 0) volume := by
  have hc : Continuous (fun t : ℝ => C * t^a) :=
    continuous_const.mul (continuous_id'.rpow_const (fun _ => Or.inr ha))
  have hr : LocallyIntegrableOn (fun t => (primeStep K t).re) (Set.Ioi 0) volume := by
    intro x hx
    obtain ⟨s,hs,hi⟩ := primeStep_integrable K x hx
    exact ⟨s,hs,hi.re⟩
  exact (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi).sub hr

end FormalDerivativeRiemann.Dedekind
