import FormalDerivativeRiemann.DedekindClassTheta
import FormalDerivativeElementary.TraceFrequency

/-! Trace duality sends the inverse class labelling a cone to a specific
inverse class. The classwise reciprocal-scale identity is a separate input. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary Finset
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

/-- Class of the different, i.e. the inverse class of the trace partner of the unit ideal. -/
noncomputable def differentClass : ClassGroup (𝓞 K) :=
  (ClassGroup.mk K (tracePartner (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)))⁻¹

noncomputable def traceClass : Equiv.Perm (ClassGroup (𝓞 K)) :=
  Function.Involutive.toPerm (fun C => differentClass K * C⁻¹)
    (by intro C; simp [mul_comm, mul_left_comm, mul_assoc])

theorem traceClass_label (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceClass K (ClassGroup.mk K I)⁻¹ = (ClassGroup.mk K (tracePartner I))⁻¹ := by
  have h : tracePartner I = tracePartner (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) * I⁻¹ := by
    apply Units.ext
    change FractionalIdeal.dual ℤ ℚ I.val = _
    rw [FractionalIdeal.dual_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rfl
  change differentClass K * ((ClassGroup.mk K I)⁻¹)⁻¹ = _
  rw [h, map_mul, map_inv, mul_inv, differentClass]

theorem traceClass_inverseRep (C : ClassGroup (𝓞 K)) :
    traceClass K C =
      (ClassGroup.mk K (tracePartner (FractionalIdeal.mk0 K (inverseRep K C))))⁻¹ := by
  rw [← traceClass_label, ClassGroup.mk_mk0, inverseRep_mk, inv_inv]

theorem sum_traceClass_theta {t : ℝ} (ht : 0 < t) :
    ∑ C : ClassGroup (𝓞 K), classTheta K (traceClass K C) t = idealTheta K t :=
  (Equiv.sum_comp (traceClass K) (fun C => classTheta K C t)).trans (sum_classTheta K ht)

/-- Only the sum of the class constants is fixed here. -/
theorem thetaReciprocity_of_classes (c : ClassGroup (𝓞 K) → ℂ)
    (h : ∀ C : ClassGroup (𝓞 K), ∀ t : ℝ, 1 < t →
      classTheta K C (1/t) + c C =
        (t : ℂ) * (classTheta K (traceClass K C) t + c (traceClass K C))) :
    thetaReciprocity K (thetaConstant K) := by
  apply (thetaReciprocity_exists_iff (K := K)).mp
  refine ⟨∑ C, c C, ?_⟩
  intro t ht
  have hp := zero_lt_one.trans ht
  have he := Finset.sum_congr (show (univ : Finset (ClassGroup (𝓞 K))) = univ from rfl) (fun C _ => h C t ht)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_classTheta K (one_div_pos.mpr hp),
    sum_traceClass_theta K hp, Equiv.sum_comp (traceClass K) c] at he
  exact he

end FormalDerivativeRiemann.Dedekind
