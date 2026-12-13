import FormalDerivativeRiemann.DedekindFibreStep

/-! At a fixed total log norm, integrate the complex axes before the real
ones. Repeated places are allowed; only their two counts enter the result. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace MeasureTheory FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

noncomputable def axisProfile (v : InfinitePlace K) : ℝ → ℂ :=
  if IsReal v then realPlaceProfile else complexPlaceProfile

noncomputable def realAxes (w : ι → InfinitePlace K) : ℕ :=
  ∑ i, if IsReal (w i) then 1 else 0

noncomputable def complexAxes (w : ι → InfinitePlace K) : ℕ :=
  ∑ i, if IsReal (w i) then 0 else 1

theorem realAxes_remove (w : ι → InfinitePlace K) (i : ι) :
    realAxes w = (if IsReal (w i) then 1 else 0) +
      realAxes (fun j : {j // j ≠ i} => w j.val) :=
  Fintype.sum_eq_add_sum_subtype_ne (fun j => if IsReal (w j) then 1 else 0) i

theorem complexAxes_remove (w : ι → InfinitePlace K) (i : ι) :
    complexAxes w = (if IsReal (w i) then 0 else 1) +
      complexAxes (fun j : {j // j ≠ i} => w j.val) :=
  Fintype.sum_eq_add_sum_subtype_ne (fun j => if IsReal (w j) then 0 else 1) i

theorem logSection_iterate (w : ι → InfinitePlace K) {g : ℝ → ℂ} {s : ℝ}
    (h : Integrable (logSection g (fun i => axisProfile (w i)) s)) :
    (∫ x, logSection g (fun i => axisProfile (w i)) s x) =
      ((mellinProduct realPlaceProfile)^[realAxes w]
        ((mellinProduct complexPlaceProfile)^[complexAxes w] g)) (Real.exp s) := by
  obtain ⟨n, hn⟩ : ∃ n, realAxes w + complexAxes w = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing ι g with
  | ind n ih =>
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      letI := hempty
      rw [logSection_empty]
      simp [realAxes, complexAxes]
    | inr hne =>
      by_cases hc : ∃ i, ¬ IsReal (w i)
      · obtain ⟨i, hi⟩ := hc
        have hr := realAxes_remove w i
        have hz := complexAxes_remove w i
        rw [if_neg hi, zero_add] at hr
        rw [if_neg hi, add_comm] at hz
        have ht := logSection_step_integrable i h
        let w' := fun j : {j // j ≠ i} => w j.val
        have small : realAxes w' + complexAxes w' < n := by
          unfold w'
          rw [hr, hz] at hn
          omega
        rw [logSection_step i h, ih _ small w' ht rfl, hr, hz,
          Function.iterate_succ_apply, show axisProfile (w i) = complexPlaceProfile
            from if_neg hi]
      · push Not at hc
        obtain ⟨i⟩ := hne
        have hr := realAxes_remove w i
        rw [if_pos (hc i), add_comm] at hr
        have hz : complexAxes w = 0 := by simp [complexAxes, hc]
        have hz' : complexAxes (fun j : {j // j ≠ i} => w j.val) = 0 := by
          simp [complexAxes, hc]
        have ht := logSection_step_integrable i h
        let w' := fun j : {j // j ≠ i} => w j.val
        have small : realAxes w' + complexAxes w' < n := by
          unfold w'
          rw [hr, hz] at hn
          omega
        rw [logSection_step i h, ih _ small w' ht rfl, hr, hz, hz',
          Function.iterate_succ_apply, show axisProfile (w i) = realPlaceProfile
            from if_pos (hc i)]
        rfl

end FormalDerivativeRiemann.Dedekind
