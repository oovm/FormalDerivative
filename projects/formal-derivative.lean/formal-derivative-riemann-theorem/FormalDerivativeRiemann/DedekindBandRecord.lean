import FormalDerivativeRiemann.DedekindBandRecovery

/-! First crossings convert unbounded global discrepancy into a discrepancy on a single comparable interval. The exponent is not decreased. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem splitResidual_record {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ C * (n:ℝ)^a <
      |splitResidual K n - splitResidual K (n/2)| := by
  classical
  let q := (2:ℝ)^a
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  have hq0 := zero_lt_one.trans hq
  let H := ∑ i ∈ range (N+2), |splitResidual K i|
  let D := max H (q*C/(q-1))
  have hD : 0 ≤ D := (sum_nonneg (fun _ _ => abs_nonneg _)).trans (le_max_left H _)
  have hex : ∃ n : ℕ, 1 ≤ n ∧ D * (n:ℝ)^a < |splitResidual K n| := by
    obtain ⟨n,hn,h⟩ := degreeOneError_exceeds K hz hlt ha hρ D 1
    rw [degreeOneError_real,norm_real,Real.norm_eq_abs] at h
    exact ⟨n,hn,h⟩
  let n := Nat.find hex
  obtain ⟨hn,hbig⟩ := Nat.find_spec hex
  change 1 ≤ n at hn
  change D * (n:ℝ)^a < |splitResidual K n| at hbig
  have hn' : N+2 ≤ n := by
    by_contra! h
    have hl : |splitResidual K n| ≤ H := single_le_sum (f := fun i => |splitResidual K i|)
      (fun i _ => abs_nonneg _) (mem_range.mpr h)
    have hh : 1 ≤ (n:ℝ)^a := Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
    exact hbig.not_ge ((hl.trans (le_max_left H _)).trans (le_mul_of_one_le_right hD hh))
  have hm : n/2 < n := by omega
  have hs : |splitResidual K (n/2)| ≤ D * ((n/2:ℕ):ℝ)^a :=
    le_of_not_gt fun hh => Nat.find_min hex hm ⟨by omega,hh⟩
  have hr : q * ((n/2:ℕ):ℝ)^a ≤ (n:ℝ)^a := by
    unfold q
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 2*(n/2) ≤ n by omega))
      (by linarith)
  have hd : q*C ≤ D * (q-1) := (div_le_iff₀ (by linarith : 0 < q-1)).mp (le_max_right _ _)
  have hu := (mul_le_mul_of_nonneg_left hs hq0.le).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hr hD :
      q * (D * ((n/2:ℕ):ℝ)^a) ≤ D * (n:ℝ)^a)
  have ht := abs_sub_abs_le_abs_sub (splitResidual K n) (splitResidual K (n/2))
  refine ⟨n,by omega,by omega,?_⟩
  apply lt_of_mul_lt_mul_left _ hq0.le
  linarith only [mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (Nat.cast_nonneg n) a),
    mul_lt_mul_of_pos_left hbig hq0,hu,mul_le_mul_of_nonneg_left ht hq0.le]

end FormalDerivativeRiemann.Dedekind
