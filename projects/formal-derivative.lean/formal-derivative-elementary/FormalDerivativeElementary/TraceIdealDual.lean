import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! Trace duality on the group of fractional ideals and its volume normalization. -/
namespace FormalDerivativeElementary

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding IsDedekindDomain
open scoped nonZeroDivisors Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def tracePartner (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ I.val) (FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero)

theorem tracePartner_twice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    tracePartner (tracePartner I) = I := by
  apply Units.ext
  exact FractionalIdeal.dual_dual ℤ ℚ I.val

theorem mem_tracePartner (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K) :
    x ∈ (tracePartner I).val ↔ ∀ y ∈ I.val, Algebra.trace ℚ K (x*y) ∈ (algebraMap ℤ ℚ).range := by
  change x ∈ FractionalIdeal.dual ℤ ℚ I.val ↔ _
  rw [FractionalIdeal.mem_dual I.ne_zero]
  simp only [Algebra.traceForm_apply]

theorem tracePartner_mul (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (tracePartner I).val * I.val * (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
  change FractionalIdeal.dual ℤ ℚ I.val * I.val * _ = _
  rw [FractionalIdeal.dual_mul_self ℤ ℚ I.ne_zero, coeIdeal_differentIdeal ℤ ℚ K (𝓞 K),
    mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]

theorem tracePartner_norm (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.absNorm (tracePartner I).val * FractionalIdeal.absNorm I.val *
      (discr K).natAbs = 1 := by
  have h := congrArg FractionalIdeal.absNorm (tracePartner_mul I)
  simpa only [map_mul, map_one, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K] using h

/-- The self-dual measure contributes a factor two at every complex place. -/
noncomputable def traceVolume (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  2 ^ nrComplexPlaces K * ZLattice.covolume (idealLattice K I)

theorem traceVolume_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceVolume I = (FractionalIdeal.absNorm I.val : ℝ) * Real.sqrt |(discr K : ℝ)| := by
  rw [traceVolume, covolume_idealLattice, inv_pow]
  have hp : (2 : ℝ)^nrComplexPlaces K ≠ 0 := by positivity
  field_simp

theorem traceVolume_mul (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceVolume (tracePartner I) * traceVolume I = 1 := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (tracePartner_norm I)
  rw [traceVolume_eq, traceVolume_eq, mul_mul_mul_comm, Real.mul_self_sqrt (abs_nonneg _)]
  simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_one, Nat.cast_natAbs, Int.cast_abs,
    Rat.cast_abs, Rat.cast_intCast] using h

end FormalDerivativeElementary
