import FormalDerivativeElementary.TraceIdealDual

/-! The algebraic trace pairing written in the actual mixed coordinates.
Complex coordinates occur in conjugate pairs, with no conjugation of the second factor. -/

namespace FormalDerivativeElementary

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def mixedTrace (z : mixedSpace K) : ℝ :=
  (∑ w, z.1 w) + ∑ w, 2 * (z.2 w).re

theorem mixedTrace_embedding (x : K) :
    mixedTrace (mixedEmbedding K x) = (Algebra.trace ℚ K x : ℝ) := by
  have h := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) ℂ (x := x))
  rw [eq_ratCast, Complex.ratCast_re, Complex.re_sum,
    ← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) (fun _ => by simp [RingHom.equivRatAlgHom_apply]),
    ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)] at h
  have he (w : InfinitePlace K) (φ : K →+* ℂ)
      (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      (φ x).re = (w.embedding x).re := by
    rw [← (mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with ha | ha
    · rw [ha]
    · rw [ha]; rfl
  simp_rw [sum_congr rfl (he _), sum_const, card_filter_mk_eq, nsmul_eq_mul] at h
  rw [h, sum_eq_sum_add_sum, mixedTrace]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro w _
    rw [mult_isReal, Nat.cast_one, one_mul, ← embedding_of_isReal_apply w.prop,
      Complex.ofReal_re, mixedEmbedding_apply_isReal]
  · apply sum_congr rfl
    intro w _
    rw [mult_isComplex, Nat.cast_ofNat, mixedEmbedding_apply_isComplex]

noncomputable def traceReadout (y : mixedSpace K) : mixedSpace K →ₗ[ℝ] ℝ where
  toFun x := mixedTrace (x*y)
  map_add' x z := by
    simp only [add_mul, mixedTrace, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.add_re,
      mul_add, sum_add_distrib]
    ring
  map_smul' r x := by
    simp only [smul_mul_assoc, mixedTrace, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      Complex.smul_re, RingHom.id_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem traceReadout_embedding (x y : K) :
    traceReadout (mixedEmbedding K y) (mixedEmbedding K x) =
      (Algebra.trace ℚ K (x*y) : ℝ) := by
  change mixedTrace (mixedEmbedding K x * mixedEmbedding K y) = _
  rw [← map_mul, mixedTrace_embedding]

end FormalDerivativeElementary
