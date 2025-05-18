import FormalDerivativeSchanuel.Lindemann.Basic

/-!
# Hermite–Lindemann for `e` and `e^{√2}`

This file specializes the vendored Lindemann–Weierstrass formalization
(`FormalDerivativeSchanuel/Lindemann/`, from Yuyang Zhao's Mathlib fork) to the
two numerical cases of the integer-domain Hermite–Lindemann theorem:

* `Real.exp 1` is transcendental over `ℤ`;
* `Real.exp (Real.sqrt 2)` is transcendental over `ℤ`.

The complex versions are stated first, then transferred to `ℝ` along the
injective embedding `ℝ → ℂ`.

Scope: this file is a local specialization of the vendored external
formalization. It is not a new derivation of Hermite–Lindemann and is not
counted as numerical migration acceptance; provenance and license are recorded
in `FormalDerivativeSchanuel/Lindemann/README.md`.
-/

noncomputable section

open LindemannWeierstrass
open Polynomial

namespace FormalDerivativeSchanuel

/-- **Hermite–Lindemann over `ℤ`**: the exponential of a nonzero algebraic complex
number is transcendental over `ℤ`. -/
theorem hermite_lindemann {a : ℂ} (ha0 : a ≠ 0) (ha : IsAlgebraic ℤ a) :
    Transcendental ℤ (Complex.exp a) :=
  transcendental_exp ha0 ha

/-- `exp 1` is transcendental over `ℤ` (complex form). -/
theorem transcendental_complex_exp_one : Transcendental ℤ (Complex.exp 1) :=
  transcendental_e

/-- `exp 1` is transcendental over `ℤ` (real form). -/
theorem transcendental_real_exp_one : Transcendental ℤ (Real.exp 1) := by
  intro h
  have hc : IsAlgebraic ℤ (Complex.exp 1) := by
    simpa [Complex.ofReal_exp] using h.algebraMap (A := ℂ)
  exact transcendental_complex_exp_one hc

/-- `√2` is algebraic over `ℤ`, as a complex number. -/
theorem isAlgebraic_complex_sqrt_two : IsAlgebraic ℤ (Real.sqrt 2 : ℂ) := by
  refine ⟨X ^ 2 - C (2 : ℤ), ?_, ?_⟩
  · exact X_pow_sub_C_ne_zero (by norm_num) (2 : ℤ)
  · simp only [map_pow, aeval_X, map_sub, aeval_C]
    have h2 : ((Real.sqrt 2 : ℂ) ^ 2) = (2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2]
    norm_num

/-- `√2` is nonzero as a complex number. -/
theorem complex_sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  norm_cast
  exact Real.sqrt_ne_zero'.mpr (by norm_num)

/-- `exp (√2)` is transcendental over `ℤ` (complex form). -/
theorem transcendental_complex_exp_sqrt_two :
    Transcendental ℤ (Complex.exp (Real.sqrt 2 : ℂ)) :=
  transcendental_exp complex_sqrt_two_ne_zero isAlgebraic_complex_sqrt_two

/-- `exp (√2)` is transcendental over `ℤ` (real form). -/
theorem transcendental_real_exp_sqrt_two : Transcendental ℤ (Real.exp (Real.sqrt 2)) := by
  intro h
  have hc : IsAlgebraic ℤ (Complex.exp (Real.sqrt 2 : ℂ)) := by
    simpa [Complex.ofReal_exp] using h.algebraMap (A := ℂ)
  exact transcendental_complex_exp_sqrt_two hc

end FormalDerivativeSchanuel
