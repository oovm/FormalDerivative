import FormalDerivativeRiemann.DedekindOrbitRadius

/-! Restricting to one torsion coordinate gives summability over ideals.
Restoring the whole finite fibre determines the constant in reciprocity. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.Units Ideal
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def classOrbit (C : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  ∑' A : ClassIdeals K C, orbitProfile K (absNorm A.val.val * t)

theorem classOrbit_summable (C : ClassGroup (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    Summable (fun A : ClassIdeals K C => orbitProfile K (absNorm A.val.val * t)) := by
  obtain ⟨b⟩ := logWeight_nonempty K
  let e := coneClassEquiv (inverseRep_mk K C)
  have hi : Function.Injective (fun A : ClassIdeals K C => e.symm (A, 1)) :=
    fun _ _ h => congrArg Prod.fst (e.symm.injective h)
  have hs := (classAverage_radial_hasSum b (inverseRep_mk K C) ht).summable.comp_injective hi
  refine hs.congr fun A => ?_
  have he := coneHeight_eq (inverseRep_mk K C) (e.symm (A, 1))
  change coneHeight K _ _ = (absNorm (e (e.symm (A, 1))).1.val.val : ℝ) at he
  rw [e.apply_symm_apply] at he
  simp only [Function.comp_apply, he]

theorem classAverage_eq_orbit (b : LogWeight K) (C : ClassGroup (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    classAverage b C t = (torsionOrder K : ℂ) * classOrbit K C t := by
  have h := classAverage_radial_hasSum b (inverseRep_mk K C) ht
  exact h.unique (cone_weight_hasSum (inverseRep_mk K C) (fun u => orbitProfile K (u * t))
    (classOrbit_summable K C ht).hasSum)

theorem classOrbit_hasSum (b : LogWeight K) (C : ClassGroup (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    HasSum (fun A : ClassIdeals K C => orbitProfile K (absNorm A.val.val * t))
      (classAverage b C t / (torsionOrder K : ℂ)) := by
  rw [classAverage_eq_orbit K b C ht, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K))]
  exact (classOrbit_summable K C ht).hasSum

theorem classOrbit_reciprocal (C : ClassGroup (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    classOrbit K C (1 / t) + (regulator K : ℂ) / torsionOrder K =
      (t : ℂ) * (classOrbit K (traceClass K C) t + (regulator K : ℂ) / torsionOrder K) := by
  obtain ⟨b⟩ := logWeight_nonempty K
  have he := classAverage_reciprocal b C ht
  rw [classAverage_eq_orbit K b C (one_div_pos.mpr ht),
    classAverage_eq_orbit K b _ ht] at he
  have hn : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  apply mul_left_cancel₀ hn
  rw [mul_add, mul_div_cancel₀ _ hn, mul_left_comm _ (t : ℂ), mul_add, mul_div_cancel₀ _ hn]
  exact he

end FormalDerivativeRiemann.Dedekind
