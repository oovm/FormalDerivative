import FormalDerivativeRiemann.DedekindShiftedInverse

/-!
# 平移后系数的边界延拓与无条件均值
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def shiftedBoundary (s : ℂ) : ℂ :=
  dslope (regularZeta K) 1 s + (s-1) / regularZeta K s

theorem shiftedBoundary_analytic :
    AnalyticOnNhd ℂ (shiftedBoundary K) {s : ℂ | 1 ≤ s.re} := by
  intro s hs
  change 1 ≤ s.re at hs
  have hf := regularZeta_analytic K s (show 0 < s.re from zero_lt_one.trans_le hs)
  exact (hf.dslope 1).add ((analyticAt_id.sub analyticAt_const).div hf (regularZeta_nonzero K hs))

theorem shiftedBoundary_series {s : ℂ} (hs : 1 < s.re) :
    shiftedBoundary K s = LSeries (fun n => (shiftedInverse K n:ℂ)) s -
      (dedekindZeta_residue K:ℂ)/(s-1) := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  have he : (fun n => (shiftedInverse K n:ℂ)) =
      (normCount K : ℕ → ℂ) + (normInverse K : ℕ → ℂ) := funext (shiftedInverse_cast K)
  have hz := continuedZeta_ne_zero_of_one_le K hs.le hn
  have hd := sub_ne_zero.mpr hn
  rw [he,LSeries_add ((normCount_summable_iff K).mpr hs) (normInverse_summable K hs),
    normCount_LSeries,← continuedZeta_eq_series K hs,normInverse_eq_reciprocal K hs,
    shiftedBoundary,dslope_of_ne _ hn,slope_def_field,regularZeta_one,(regularZeta_near K hn).eq_of_nhds]
  field_simp
  <;> ring

theorem shiftedInverse_mean :
    Tendsto (fun x : ℝ => (∑ k ∈ Icc 0 ⌊x⌋₊, shiftedInverse K k) / x)
      atTop (𝓝 (dedekindZeta_residue K)) := by
  obtain ⟨C,hC⟩ := shiftedInverse_range_bound K
  exact WienerIkehara.tendsto_sum_div hC (shiftedBoundary_analytic K).continuousOn
    (fun _ hs => shiftedBoundary_series K hs) (fun n => (shiftedInverse_bounds K n).1)

end FormalDerivativeRiemann.Dedekind
