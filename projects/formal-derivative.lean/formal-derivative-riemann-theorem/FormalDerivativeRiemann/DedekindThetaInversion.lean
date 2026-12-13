import FormalDerivativeRiemann.DedekindOrbitProfile

/-! The norm weight is multiplicative on ideals; in logarithmic coordinates
the norm constraint is additive. The independent input for inversion is
Poisson summation on the trace dual. The trace involution permutes classes. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem MeasureTheory
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

open Ideal

theorem classTheta_eq_orbit (C : ClassGroup (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    classTheta K C t = (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K) * classOrbit K C t := by
  unfold classTheta classOrbit
  rw [← tsum_mul_left]
  exact tsum_congr fun J => archProfile_eq_orbitProfile K
    (mul_pos (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J.val)) ht)

noncomputable def orbitConstant : ℂ :=
  (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K) * ((regulator K : ℂ) / torsionOrder K)

theorem classTheta_inversion (C : ClassGroup (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    classTheta K C (1 / t) + orbitConstant K =
      (t : ℂ) * (classTheta K (traceClass K C) t + orbitConstant K) := by
  rw [classTheta_eq_orbit K C (one_div_pos.mpr ht), classTheta_eq_orbit K _ ht,
    orbitConstant, ← mul_add, ← mul_add, classOrbit_reciprocal K C ht, mul_left_comm]

theorem idealTheta_reciprocity : thetaReciprocity K (thetaConstant K) :=
  thetaReciprocity_of_classes K (fun _ => orbitConstant K)
    (fun C _ ht => classTheta_inversion K C (zero_lt_one.trans ht))

theorem idealTheta_inversion {t : ℝ} (ht : 0 < t) :
    idealTheta K (1 / t) + thetaConstant K = (t : ℂ) * (idealTheta K t + thetaConstant K) :=
  (idealTheta_reciprocity K).all_positive t ht

end FormalDerivativeRiemann.Dedekind
