import FormalDerivativeRiemann.DedekindFibreIterate

/-! A complex distinguished place in a mixed signature requires one swap.
The two products are compared only on the positive half-line. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace MeasureTheory FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

theorem logSection_signature (v : InfinitePlace K) (w : ι → InfinitePlace K) {s : ℝ}
    (h : Integrable (logSection (axisProfile v) (fun i => axisProfile (w i)) s)) :
    (∫ x, logSection (axisProfile v) (fun i => axisProfile (w i)) s x) =
      signatureProfile ((if IsReal v then 1 else 0) + realAxes w)
        ((if IsReal v then 0 else 1) + complexAxes w) (Real.exp s) := by
  by_cases hv : IsReal v
  · rw [logSection_iterate w h, ite_eq_left hv, ite_eq_left hv, zero_add, add_comm 1,
      signatureProfile, show axisProfile v = realPlaceProfile from ite_eq_left hv]
  rw [ite_eq_right hv, ite_eq_right hv, zero_add, add_comm 1]
  by_cases hr : ∃ i, IsReal (w i)
  · obtain ⟨i, hi⟩ := hr
    let w' := fun j : {j // j ≠ i} => w j.val
    have hr := realAxes_remove w i
    have hc := complexAxes_remove w i
    rw [ite_eq_left hi, add_comm] at hr
    rw [ite_eq_left hi, zero_add] at hc
    have swap : logSection (mellinProduct (axisProfile (w i)) (axisProfile v))
        (fun j => axisProfile (w' j)) s =
        logSection (mellinProduct complexPlaceProfile realPlaceProfile)
          (fun j => axisProfile (w' j)) s := by
      funext x
      rw [logSection, logSection, show axisProfile v = complexPlaceProfile from ite_eq_right hv,
        show axisProfile (w i) = realPlaceProfile from ite_eq_left hi, mellinProduct_exp_comm]
    have ht := logSection_step_integrable i h
    rw [swap] at ht
    rw [logSection_step i h, swap, logSection_iterate w' ht, hr, hc, signatureProfile,
      Function.iterate_succ_apply]
  · push Not at hr
    have hz : realAxes w = 0 := by simp [realAxes, hr]
    rw [logSection_iterate w h, hz, signatureProfile, Nat.add_sub_cancel,
      Function.iterate_zero_apply, show axisProfile v = complexPlaceProfile from ite_eq_right hv]

open NumberField.Units.dirichletUnitTheorem
variable [NumberField K]

theorem realAxes_all (K : Type*) [Field K] [NumberField K] :
    realAxes (fun v : InfinitePlace K => v) = nrRealPlaces K := by
  rw [realAxes, InfinitePlace.sum_eq_sum_add_sum]
  simp only [ite_eq_left (Subtype.prop _), ite_eq_right (not_isReal_iff_isComplex.mpr
    (Subtype.prop _)), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, mul_zero, add_zero]

theorem complexAxes_all (K : Type*) [Field K] [NumberField K] :
    complexAxes (fun v : InfinitePlace K => v) = nrComplexPlaces K := by
  rw [complexAxes, InfinitePlace.sum_eq_sum_add_sum]
  simp only [ite_eq_left (Subtype.prop _), ite_eq_right (not_isReal_iff_isComplex.mpr
    (Subtype.prop _)), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, mul_zero, zero_add]

theorem placeDensity_section (s : ℝ) (x : logSpace K) :
    (∏ w, placeDensity w (logFibre s x w)) =
      logSection (axisProfile (w₀ : InfinitePlace K))
        (fun i : {w : InfinitePlace K // w ≠ w₀} => axisProfile i.val) s x := by
  have he (i : {w : InfinitePlace K // w ≠ w₀}) : logFibre s x i.val = x i := by
    simp [logFibre, i.property]
  have ha (v : InfinitePlace K) (u : ℝ) : placeDensity v u = axisProfile v (Real.exp u) := by
    simp [axisProfile, placeDensity, ite_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ w₀, logSection]
  simp only [he, ha, show logFibre s x w₀ = s - ∑ i, x i by simp [logFibre]]

theorem placeDensity_signature (K : Type*) [Field K] [NumberField K] (s : ℝ)
    (h : Integrable (fun x : logSpace K => ∏ w, placeDensity w (logFibre s x w))) :
    (∫ x : logSpace K, ∏ w, placeDensity w (logFibre s x w)) =
      signatureProfile (nrRealPlaces K) (nrComplexPlaces K) (Real.exp s) := by
  let v : InfinitePlace K := w₀
  let w := fun i : {j : InfinitePlace K // j ≠ v} => i.val
  have eq : (fun x : logSpace K => ∏ j, placeDensity j (logFibre s x j)) =
      logSection (axisProfile v) (fun i => axisProfile (w i)) s :=
    funext (placeDensity_section s)
  rw [eq] at h
  have H := logSection_signature v w (s := s) h
  have hr := (realAxes_remove (fun j : InfinitePlace K => j) v).symm.trans (realAxes_all K)
  have hc := (complexAxes_remove (fun j : InfinitePlace K => j) v).symm.trans (complexAxes_all K)
  rw [← hr, ← hc]
  exact (congrArg (fun f : logSpace K → ℂ => ∫ x, f x) eq).trans H

end FormalDerivativeRiemann.Dedekind
