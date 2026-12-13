import FormalDerivativeRiemann.DedekindFibreSplit

/-! Integrate the selected coordinate first. Fubini passes absolute
integrability to the remaining section at the very same total log norm. -/

namespace FormalDerivativeRiemann.Dedekind

open MeasureTheory FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι]

private theorem integral_single_axis (i : ι) (f : ℝ → ℂ) :
    (∫ y : {j : ι // j = i} → ℝ, f (y ⟨i, rfl⟩)) = ∫ v, f v := by
  letI : Unique {j : ι // j = i} := ⟨⟨⟨i,rfl⟩⟩, fun j => Subtype.ext j.property⟩
  exact (volume_preserving_funUnique {j : ι // j = i} ℝ).integral_comp' f

theorem splitSection_integral_one (i : ι) (g : ℝ → ℂ) (F : ι → ℝ → ℂ) (s : ℝ)
    (x : {j : ι // j ≠ i} → ℝ) :
    (∫ y, splitSection i g F s (y, x)) =
      logSection (mellinProduct (F i) g) (fun j => F j.val) s x := by
  unfold splitSection logSection
  dsimp only
  rw [integral_mul_const, mellinProduct_log_left]
  exact congrArg (· * ∏ j, F j.val (Real.exp (x j)))
    (integral_single_axis i (fun v => F i (Real.exp v) *
      g (Real.exp ((s - ∑ j, x j) - v))))

theorem logSection_step_integrable (i : ι) {g : ℝ → ℂ} {F : ι → ℝ → ℂ} {s : ℝ}
    (h : Integrable (logSection g F s)) :
    Integrable (logSection (mellinProduct (F i) g) (fun j : {j // j ≠ i} => F j.val) s) := by
  have hi := (logSection_split_integrable i h).integral_prod_right
  exact hi.congr (Filter.Eventually.of_forall (splitSection_integral_one i g F s))

theorem logSection_step (i : ι) {g : ℝ → ℂ} {F : ι → ℝ → ℂ} {s : ℝ}
    (h : Integrable (logSection g F s)) :
    (∫ x, logSection g F s x) =
      ∫ x, logSection (mellinProduct (F i) g) (fun j : {j // j ≠ i} => F j.val) s x := by
  rw [logSection_split_integral i, integral_prod_symm _ (logSection_split_integrable i h)]
  exact integral_congr_ae (Filter.Eventually.of_forall (splitSection_integral_one i g F s))

theorem logSection_empty [IsEmpty ι] (g : ℝ → ℂ) (F : ι → ℝ → ℂ) (s : ℝ) :
    (∫ x, logSection g F s x) = g (Real.exp s) := by
  have hv : (volume : Measure (ι → ℝ)) Set.univ = 1 :=
    Measure.pi_empty_univ (fun _ : ι => (volume : Measure ℝ))
  simp [logSection, measureReal_def, hv]

end FormalDerivativeRiemann.Dedekind
