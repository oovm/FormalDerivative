import FormalDerivativeSzpiro.MarkedAffine

/-! Moving from a marked affine parameter to the projective triple
costs nothing at finite places and at most log 2 per embedding. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]

theorem finite_sup (v : NumberField.FinitePlace K) (t : K) :
    (⨆ i, v (affine t i)) = max 1 (v t) := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i
    · exact le_max_right _ _
    · change v (-(t+1)) ≤ _
      rw [show v (-(t+1)) = v (t+1) from map_neg_eq_map v.val _,max_comm]
      simpa only [map_one] using v.add_le t 1
    · change v 1 ≤ _
      rw [map_one]
      exact le_max_left _ _
  · have h (i : Fin 3) := le_ciSup (Finite.bddAbove_range
      (fun j : Fin 3 => v (affine t j))) i
    refine max_le ?_ (h 0)
    have h2 := h 2
    change v 1 ≤ _ at h2
    rwa [map_one] at h2

omit [NumberField K] in
theorem arch_sup (v : InfinitePlace K) (t : K) :
    Real.log (⨆ i, v (affine t i)) ≤ Real.posLog (v t) + Real.log 2 := by
  have h1 : 1 ≤ ⨆ i, v (affine t i) := by
    have h := le_ciSup (Finite.bddAbove_range (fun j : Fin 3 => v (affine t j))) 2
    change v 1 ≤ _ at h
    rwa [map_one] at h
  have hlt : (⨆ i, v (affine t i)) ≤ max 1 (v t) * 2 := by
    have hl := le_max_left (1:ℝ) (v t)
    have hr := le_max_right (1:ℝ) (v t)
    apply ciSup_le
    intro i
    fin_cases i
    · change v t ≤ _
      linarith
    · change v (-(t+1)) ≤ _
      rw [show v (-(t+1)) = v (t+1) from map_neg_eq_map v.val _]
      have hv : v (t+1) ≤ v t + 1 := by
        have h := v.val.add_le t 1
        rw [map_one] at h
        exact h
      linarith
    · change v 1 ≤ _
      rw [map_one]
      linarith
  rw [Real.posLog_eq_log_max_one (show 0 ≤ v t from v.val.nonneg _),
    ← Real.log_mul (by positivity) (by norm_num)]
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) hlt

noncomputable def archError (K : Type*) [Field K] [NumberField K] : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log 2

theorem affine_height {t : K} (ht : t ≠ 0) :
    logHeight (affine t) ≤ logHeight₁ t + archError K := by
  have hf : (∑ᶠ P : Place K, Real.log (⨆ i, FinitePlace.mk P (affine t i))) =
      ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v t) := by
    let e := (FinitePlace.equivHeightOneSpectrum (K := K)).symm
    refine finsum_eq_of_bijective e e.bijective fun P => ?_
    change Real.log (⨆ i, FinitePlace.mk P (affine t i)) = Real.posLog (FinitePlace.mk P t)
    rw [finite_sup,Real.posLog_eq_log_max_one (show 0 ≤ FinitePlace.mk P t from (FinitePlace.mk P).val.nonneg _)]
  rw [height_places (show affine t 0 ≠ 0 from ht),hf,NumberField.logHeight₁_eq,
    add_right_comm _ _ (archError K),archError,← Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro v _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (arch_sup v t) (Nat.cast_nonneg _)

end FormalDerivative.Szpiro.FieldProfile.Line
