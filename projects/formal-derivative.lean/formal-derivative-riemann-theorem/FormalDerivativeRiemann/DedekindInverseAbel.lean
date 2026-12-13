import FormalDerivativeRiemann.DedekindAbelCrossing

/-! Read the boundary of the reciprocal through the actual signed inverse coefficients. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def inverseHarmonicTerm (i : ℕ) : ℝ := (normInverse K i).re / i

theorem inverseHarmonic_abel {s : ℝ} (hs : 1 < s) :
    HasSum (fun i : ℕ => (i:ℝ)^(1-s) * inverseHarmonicTerm K i)
      (((s:ℂ)-1) / regularZeta K s).re := by
  have h : 1 < (s:ℂ).re := hs
  have hn : (s:ℂ) ≠ 1 := by intro he; rw [he,one_re] at h; exact lt_irrefl _ h
  have hz := continuedZeta_ne_zero_of_one_le K h.le hn
  have he : ((s:ℂ)-1) / regularZeta K s = LSeries (normInverse K) s := by
    rw [normInverse_eq_reciprocal K h,(regularZeta_near K hn).eq_of_nhds]
    have hd := sub_ne_zero.mpr hn
    field_simp
  rw [he]
  have ht : HasSum (LSeries.term (normInverse K) s) (LSeries (normInverse K) s) :=
    (normInverse_summable K h).hasSum
  have heq : (fun i : ℕ => (i:ℝ)^(1-s) * inverseHarmonicTerm K i) =
      (fun i => (LSeries.term (normInverse K) s i).re) := by
    funext n
    by_cases hn : n = 0
    · simp [hn,inverseHarmonicTerm]
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn,← normInverse_real K n,← ofReal_natCast,
      ← ofReal_cpow hp.le,← ofReal_div,ofReal_re,inverseHarmonicTerm,Real.rpow_sub hp,Real.rpow_one]
    field_simp
  rw [heq]
  exact Complex.hasSum_re ht

theorem inverseHarmonic_boundary :
    Tendsto (fun s : ℝ => (((s:ℂ)-1) / regularZeta K s).re) (𝓝[>] 1) (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
  have hz := (regularZeta_analytic K 1 (by simp)).continuousAt.tendsto.comp ht
  have h := (ht.sub_const 1).div hz (regularZeta_nonzero K (by simp : 1 ≤ (1:ℂ).re))
  simpa [Function.comp_def] using (continuous_re.tendsto _).comp h

theorem inverseHarmonic_jump : Tendsto (inverseHarmonicTerm K) atTop (𝓝 0) := by
  have h := inversePartial_mean K
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have h2 := h.mul (show Tendsto (fun n : ℕ => (n:ℂ) / ((n+1:ℕ):ℂ)) atTop (𝓝 1) by
    simpa using (tendsto_natCast_div_add_atTop (𝕜 := ℂ) 1))
  have h3 := h1.sub h2
  rw [zero_mul,sub_zero] at h3
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine ((continuous_re.tendsto _).comp h3).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,inversePartial,Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℂ) ≠ 0),← sub_div,
    add_sub_cancel_left,← normInverse_real K (n+1),← ofReal_natCast,← ofReal_div,ofReal_re]
  rfl

end FormalDerivativeRiemann.Dedekind
