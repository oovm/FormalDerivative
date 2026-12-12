import FormalDerivativeRiemann.DedekindSmoothClass

/-!
# 光滑对数权重与 Dedekind ζ 的任意阶格点差分

先在整个混合空间证明齐次性，再限制到各理想格。与原级数的识别只在实部大于一时使用。
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.Units NumberField.mixedEmbedding Ideal Complex
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K] (W : LogWeight K) (J : (Ideal (𝓞 K))⁰)

noncomputable def archZetaKernel (s : ℂ) (x : mixedSpace K) : ℂ :=
  if mixedEmbedding.norm x = 0 then 0 else
    (W.val (logMap x) : ℂ) * (1 / (((mixedEmbedding.norm x / absNorm J.val : ℝ) : ℂ) ^ s))

theorem archZetaKernel_smul {c : ℝ} (hc : c ≠ 0) (s : ℂ) (x : mixedSpace K) :
    archZetaKernel W J s (c • x) =
      (1 / (((|c| ^ Module.finrank ℚ K : ℝ) : ℂ) ^ s)) * archZetaKernel W J s x := by
  unfold archZetaKernel
  rw [mixedEmbedding.norm_smul]
  by_cases hx : mixedEmbedding.norm x = 0
  · simp [hx]
  rw [ite_eq_right (mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr hc)) hx), ite_eq_right hx,
    logMap_real_smul hx hc, mul_div_assoc, ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity)
      (div_nonneg (mixedEmbedding.norm_nonneg _) (Nat.cast_nonneg _))]
  ring

noncomputable def smoothZetaTerm (s : ℂ) (x : ArchLattice K J) : ℂ :=
  archZetaKernel W J s x.val

theorem smoothZetaTerm_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (smoothZetaTerm W J s) (coneSeries K J s) := by
  apply smoothLatticeTerm_hasSum W (w := fun t => 1 / (t : ℂ) ^ s)
  exact (classZeta_cone_hasSum (J := J) (C := (ClassGroup.mk0 J)⁻¹) (inv_inv _).symm hs).summable.hasSum

theorem smoothZetaTerm_scale (m : ℕ) [NeZero m] (s : ℂ) (x : ArchLattice K J) :
    smoothZetaTerm W J s (m • x) =
      (1 / (((m ^ Module.finrank ℚ K : ℕ) : ℂ) ^ s)) * smoothZetaTerm W J s x := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hv : (m • x : ArchLattice K J).val = (m : ℝ) • x.val := by
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  rw [smoothZetaTerm, hv, archZetaKernel_smul W J hm, abs_of_nonneg (Nat.cast_nonneg _),
    ← Nat.cast_pow, ofReal_natCast, smoothZetaTerm]

theorem smoothDefect_eq (m : ℕ) [NeZero m] (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    scaleDefect (m ^ Module.finrank ℚ K) m ((latticeDiff K J m)^[k] (smoothZetaTerm W J s)) =
      iteratedConeDefect K m k s J := by
  have h := smoothZetaTerm_hasSum W J hs
  rw [(lattice_scaleDefect K J m h.summable k).2, iteratedConeDefect_eq K m k hs, mul_assoc]
  unfold scaleDefect
  simp_rw [smoothZetaTerm_scale W J m s]
  rw [tsum_mul_left, h.tsum_eq, dilationFactor]
  ring

noncomputable def smoothReadout (m k : ℕ) (s : ℂ) : ℂ :=
  (∑ C : ClassGroup (𝓞 K), scaleDefect (m ^ Module.finrank ℚ K) m
    ((latticeDiff K (inverseRep K C) m)^[k] (smoothZetaTerm W (inverseRep K C) s))) /
    (torsionOrder K : ℂ)

theorem smoothReadout_eq (m : ℕ) [NeZero m] (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    smoothReadout W m k s =
      ((m ^ Module.finrank ℚ K : ℕ) : ℂ)^k * dilationFactor (m ^ Module.finrank ℚ K) s *
        dedekindZeta K s := by
  rw [← latticeReadout_eq K m k hs]
  unfold smoothReadout latticeReadout
  simp_rw [smoothDefect_eq W _ m k hs]

end FormalDerivativeRiemann.Dedekind
