import FormalDerivativeRiemann.DedekindCofactorMean

/-! All cofactors belong to the same interval of large primes. Keep the lower cutoff in the limiting coefficient. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def cofactorBalance (N d : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 d, cofactorMass K N d m * (normInverse K m).re

theorem blockCoefficient_eq (d : ℕ) :
    blockCoefficient K d = ∑ m ∈ Icc 1 d, (1/(m:ℝ) - 1/(d:ℝ)) * (normInverse K m).re := by
  have he : (∑ i ∈ range (d+1), inverseHarmonicTerm K i) =
      ∑ i ∈ Icc 1 d, inverseHarmonicTerm K i := by
    rw [show range (d+1) = Icc 0 d by ext; simp,
      show Icc 1 d = Ioc 0 d from Icc_succ_left_eq_Ioc _ _,← Finset.sum_Ioc_add_eq_sum_Icc
      (Nat.zero_le d)]
    simp [inverseHarmonicTerm]
  rw [sum_range_succ] at he
  simp only [sub_mul,one_div,inv_mul_eq_div,Finset.sum_sub_distrib,← Finset.sum_div]
  rw [blockCoefficient,sub_div,← Complex.re_sum,← show inversePartial K d = ∑ i ∈ Icc 1 d, normInverse K i from rfl]
  unfold inverseHarmonicTerm at he ⊢
  linarith only [he]

theorem cofactorBalance_mean (d : ℕ) :
    Tendsto (fun N : ℕ => Real.log N * cofactorBalance K N d / N) atTop
      (𝓝 (blockCoefficient K d)) := by
  rw [blockCoefficient_eq]
  have h := tendsto_finsetSum (Icc 1 d) fun m hm =>
    (cofactorMass_mean K (mem_Icc.mp hm).1 (mem_Icc.mp hm).2).mul_const (normInverse K m).re
  refine h.congr fun N => ?_
  rw [cofactorBalance,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun m _ => ?_
  ring

theorem cofactorBalance_small {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ d : ℕ in atTop, ∀ᶠ N : ℕ in atTop, |Real.log N * cofactorBalance K N d / N| < ε := by
  exact (blockCoefficient_return K he).mono fun d hd =>
    (cofactorBalance_mean K d).abs.eventually (gt_mem_nhds hd)

end FormalDerivativeRiemann.Dedekind
