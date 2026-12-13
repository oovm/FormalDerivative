import FormalDerivativeRiemann.DedekindLogConvolution

/-! The distinguished factor receives the remaining logarithmic mass.
Split off one free coordinate without choosing an ordering of the places. -/

namespace FormalDerivativeRiemann.Dedekind

open MeasureTheory FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι]

noncomputable def logSection (g : ℝ → ℂ) (F : ι → ℝ → ℂ) (s : ℝ) (x : ι → ℝ) : ℂ :=
  g (Real.exp (s - ∑ j, x j)) * ∏ j, F j (Real.exp (x j))

noncomputable def splitSection (i : ι) (g : ℝ → ℂ) (F : ι → ℝ → ℂ) (s : ℝ)
    (p : ({j : ι // j = i} → ℝ) × ({j : ι // j ≠ i} → ℝ)) : ℂ :=
  let v := p.1 ⟨i,rfl⟩
  (F i (Real.exp v) * g (Real.exp ((s - ∑ j, p.2 j) - v))) *
    ∏ j, F j.val (Real.exp (p.2 j))

theorem logSection_split (i : ι) (g : ℝ → ℂ) (F : ι → ℝ → ℂ) (s : ℝ) (x : ι → ℝ) :
    logSection g F s x = splitSection i g F s
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i) x) := by
  change g (Real.exp (s - ∑ j, x j)) * (∏ j, F j (Real.exp (x j))) =
    (F i (Real.exp (x i)) * g (Real.exp ((s - ∑ j : {j // j ≠ i}, x j.val) - x i))) *
      ∏ j : {j // j ≠ i}, F j.val (Real.exp (x j.val))
  rw [Fintype.sum_eq_add_sum_subtype_ne x i,
    Fintype.prod_eq_mul_prod_subtype_ne (fun j => F j (Real.exp (x j))) i,
    add_comm (x i), ← sub_sub]
  ring

private theorem split_preserving (i : ι) :
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i))
      volume (volume.prod volume) := by
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i)
  rw [Measure.volume_eq_prod,
    Subsingleton.elim (Subtype.fintype (fun j : ι => j = i)) (Fintype.subtypeEq i)] at he
  exact he

theorem logSection_split_integrable (i : ι) {g : ℝ → ℂ} {F : ι → ℝ → ℂ} {s : ℝ}
    (h : Integrable (logSection g F s)) :
    Integrable (splitSection i g F s) (volume.prod volume) := by
  have he := split_preserving i
  rw [← he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  apply h.congr
  exact Filter.Eventually.of_forall (logSection_split i g F s)

theorem logSection_split_integral (i : ι) (g : ℝ → ℂ) (F : ι → ℝ → ℂ) (s : ℝ) :
    (∫ x, logSection g F s x) = ∫ p, splitSection i g F s p ∂(volume.prod volume) := by
  have he := split_preserving i
  rw [← he.integral_comp' (splitSection i g F s)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (logSection_split i g F s)

end FormalDerivativeRiemann.Dedekind
