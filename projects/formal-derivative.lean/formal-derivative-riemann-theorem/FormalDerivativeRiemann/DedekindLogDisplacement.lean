import FormalDerivativeRiemann.DedekindPrincipalLattice

/-! Keep all weighted logarithms before projecting away the distinguished
place. The missing coordinate is fixed by the actual multiplicative norm. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {q : K}
open NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem

noncomputable def placeLog (y : mixedSpace K) (w : InfinitePlace K) : ℝ :=
  mult w * Real.log (normAtPlace w y)

noncomputable def displacement (y : mixedSpace K) : logSpace K :=
  fun w => placeLog y w.val

theorem sum_placeLog {y : mixedSpace K} (hy : mixedEmbedding.norm y ≠ 0) :
    ∑ w, placeLog y w = Real.log (mixedEmbedding.norm y) := by
  rw [mixedEmbedding.norm_apply, Real.log_prod
    (fun w _ => pow_ne_zero _ (mixedEmbedding.norm_ne_zero_iff.mp hy w))]
  simp only [Real.log_pow, placeLog]

theorem logFibre_displace (s : ℝ) (x : logSpace K) {y : mixedSpace K}
    (hy : mixedEmbedding.norm y ≠ 0) (w : InfinitePlace K) :
    logFibre (s + Real.log (mixedEmbedding.norm y)) (displacement y + x) w =
      placeLog y w + logFibre s x w := by
  by_cases hw : w = w₀
  · subst w
    rw [← sum_placeLog hy, Fintype.sum_eq_add_sum_subtype_ne (placeLog y) w₀]
    simp only [logFibre, dite_eq_left, Pi.add_apply, Finset.sum_add_distrib, displacement]
    ring
  · simp [logFibre, hw, displacement]

noncomputable def archAxes (s : ℝ) (x : logSpace K) (w : InfinitePlace K) : ℝ :=
  Real.exp ((mult w : ℝ)⁻¹ * logFibre s x w)

theorem archAxes_displace (s : ℝ) (x : logSpace K) {y : mixedSpace K}
    (hy : mixedEmbedding.norm y ≠ 0) (w : InfinitePlace K) :
    archAxes (s + Real.log (mixedEmbedding.norm y)) (displacement y + x) w =
      normAtPlace w y * archAxes s x w := by
  have hp := lt_of_le_of_ne (normAtPlace_nonneg w y)
    (Ne.symm (mixedEmbedding.norm_ne_zero_iff.mp hy w))
  rw [archAxes, logFibre_displace s x hy, placeLog, mul_add,
    inv_mul_cancel_left₀ mult_coe_ne_zero, Real.exp_add, Real.exp_log hp]
  rfl

theorem fibreScale_principal (hq : q ≠ 0)
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ q * I.val)
    {t : ℝ} (ht : 0 < t) (x : logSpace K) (w : InfinitePlace K) :
    fibreScale I t (displacement (mixedEmbedding K q) + x) w =
      w q * fibreScale J t x w := by
  have hn : mixedEmbedding.norm (mixedEmbedding K q) ≠ 0 := by
    exact fun hz => hq ((map_eq_zero (mixedEmbedding K)).mp
      ((norm_eq_zero_iff' ⟨q, rfl⟩).mp hz))
  have he : Real.log (t / traceVolume I) =
      Real.log (t / traceVolume J) + Real.log (mixedEmbedding.norm (mixedEmbedding K q)) := by
    rw [Real.log_div ht.ne' (traceVolume_pos I).ne',
      Real.log_div ht.ne' (traceVolume_pos J).ne', traceVolume_principal h,
      Real.log_mul hn (traceVolume_pos I).ne']
    ring
  change archAxes (Real.log (t / traceVolume I)) _ _ = _
  rw [he, archAxes_displace _ _ hn, normAtPlace_apply]
  rfl

end FormalDerivativeRiemann.Dedekind
