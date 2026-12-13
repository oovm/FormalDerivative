import FormalDerivativeRiemann.DedekindPrimeEnvelope

/-! Simultaneous control of the normalized signed block, valid for every increasing or oscillating cutoff tending to infinity below the prime envelope. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem cofactorBalance_uniform {N j d : ℕ} (hN : primeAccuracy K N j)
    (hd : d ∈ Icc 1 j) :
    |Real.log N * cofactorBalance K N d / N - blockCoefficient K d| ≤ 1/((j:ℝ)+1) := by
  have ht := (primeTolerance_pos K j).le
  rw [cofactorBalance,Finset.mul_sum,Finset.sum_div,blockCoefficient_eq,← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ Icc 1 d, primeTolerance K j * ‖normCount K m‖ := by
      refine sum_le_sum fun m hm => ?_
      rw [← mul_assoc,← div_mul_eq_mul_div,← sub_mul,abs_mul]
      exact mul_le_mul (hN N le_rfl d hd m hm).le
        ((abs_re_le_norm _).trans (normInverse_le_normCount K m)) (abs_nonneg _) ht
    _ ≤ primeTolerance K j * (1 + ∑ m ∈ Icc 1 j, ‖normCount K m‖) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ ht
      exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (mem_Icc.mp hd).2)
        (fun _ _ _ => norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)
    _ = _ := by rw [primeTolerance,div_mul_cancel₀ _ (by positivity)]

theorem cofactorBalance_moving {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hu : ∀ᶠ n in atTop, d n ≤ primeEnvelope K n) :
    Tendsto (fun n : ℕ => Real.log n * cofactorBalance K n (d n) / n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => 1/((primeEnvelope K n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (primeEnvelope_unbounded K)
  have he : Tendsto (fun n : ℕ => Real.log n * cofactorBalance K n (d n) / n -
      blockCoefficient K (d n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hu,hd.eventually (eventually_ge_atTop 1)] with n hn h1
    rw [Real.norm_eq_abs]
    exact cofactorBalance_uniform K (primeEnvelope_spec K n) (mem_Icc.mpr ⟨h1,hn⟩)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using
    he.add ((blockCoefficient_tendsto K).comp hd)

theorem cofactorNorms_moving {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hu : ∀ᶠ n in atTop, d n ≤ primeEnvelope K n) :
    Tendsto (fun N : ℕ => ((Real.log N : ℝ) : ℂ) *
      (∑ k ∈ cofactorNorms N (d N), (inversePrefix K N.sqrt *
        (inversePrefix K N.sqrt * normCount K)) k) / (N:ℂ)) atTop (𝓝 0) := by
  have h := (cofactorBalance_moving K hd hu).ofReal
  rw [ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [hu,hd.eventually (eventually_gt_atTop 0)] with n hn h1
  rw [cofactorBalance_original K h1 (Nat.le_sqrt.mp (hn.trans (primeEnvelope_le K n))),
    ofReal_div,ofReal_mul,ofReal_natCast]

theorem inverseHarmonic_tendsto :
    Tendsto (fun n => ∑ i ∈ range n, inverseHarmonicTerm K i) atTop (𝓝 0) := by
  have hv : Tendsto (fun n : ℕ => (inversePartial K n).re / (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,← ofReal_natCast] using
      (continuous_re.tendsto _).comp (inversePartial_mean K)
  have h := (blockCoefficient_tendsto K).add (hv.sub (inverseHarmonic_jump K))
  simpa only [blockCoefficient,sub_div,inverseHarmonicTerm,sub_add_cancel,sub_zero,zero_add] using h

end FormalDerivativeRiemann.Dedekind
