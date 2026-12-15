import FormalDerivativeCollatz.CoupledRelayBudget

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Count inputs only. The final output is allowed to be a new visit. -/
def VisitsAtMost (x t B : ℕ) : Prop :=
  ∀ y, ((range t).filter (fun j => shortcut^[j] x = y)).card ≤ B

theorem simple_cover (x t : ℕ) :
    ∃ k ≤ t, Set.InjOn (fun j => shortcut^[j] x) (Set.Iio k) ∧
      ∀ i < t, ∃ j < k, shortcut^[i] x = shortcut^[j] x := by
  classical
  by_cases he : ∃ b, ∃ a < b, shortcut^[a] x = shortcut^[b] x
  · let b := Nat.find he
    obtain ⟨a,ha,hab⟩ := Nat.find_spec he
    change a < b at ha
    change shortcut^[a] x = shortcut^[b] x at hab
    refine ⟨min b t,min_le_right _ _,?_,?_⟩
    · intro i hi j hj h
      change i < min b t at hi
      change j < min b t at hj
      rcases lt_trichotomy i j with hlt|rfl|hlt
      · exact (Nat.find_min he (lt_min_iff.mp hj).1 ⟨i,hlt,h⟩).elim
      · rfl
      · exact (Nat.find_min he (lt_min_iff.mp hi).1 ⟨j,hlt,h.symm⟩).elim
    · intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        by_cases h : i < b
        · exact ⟨i,lt_min h hi,rfl⟩
        obtain ⟨j,hj,hj'⟩ := ih (i-b+a) (by omega) (by omega)
        refine ⟨j,hj,?_⟩
        rwa [iterate_add_apply,hab,← iterate_add_apply,Nat.sub_add_cancel (by omega : b ≤ i)] at hj'
  · refine ⟨t,le_rfl,?_,fun i hi => ⟨i,hi,rfl⟩⟩
    intro i _ j _ h
    exact le_antisymm (le_of_not_gt fun h' => he ⟨i,j,h',h.symm⟩)
      (le_of_not_gt fun h' => he ⟨j,i,h',h⟩)

theorem visits_error {x t B p : ℕ} (hx : 0 < x) (hh : AboveUntil x (32^p) t)
    (hv : VisitsAtMost x t B) : pathError x t ≤ (B:ℝ)*joinError p := by
  obtain ⟨k,hk,hi,hc⟩ := simple_cover x t
  let f := fun j => shortcut^[j] x
  have hm : ∀ i ∈ range t, f i ∈ (range k).image f := by
    intro i hi
    obtain ⟨j,hj,he⟩ := hc i (mem_range.mp hi)
    exact mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩
  have hi' : Set.InjOn f (↑(range k) : Set ℕ) := hi.mono (fun _ h => mem_range.mp h)
  have h : ∑ j ∈ range t, (f j : ℝ)⁻¹ ≤ (B:ℝ)*∑ j ∈ range k, (f j : ℝ)⁻¹ := by
    rw [← sum_fiberwise_of_maps_to' hm (fun y => (y:ℝ)⁻¹),
      ← sum_image (g := f) (f := fun y : ℕ => (y:ℝ)⁻¹) hi',mul_sum]
    apply sum_le_sum
    intro y _
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hv y)) (by positivity)
  have hb := prefix_reciprocal_tail hi (range k) (by exact Subset.rfl) p
    (fun j hj => hh j ((mem_range.mp hj).trans_le hk))
  refine (pathError_between hx t).2.trans ?_
  unfold joinError
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
    (by norm_num)

theorem visits_of_simple {x t B : ℕ} (hb : 1 ≤ B)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t)) :
    VisitsAtMost x t B := by
  intro y
  refine le_trans (card_le_one.mpr ?_) hb
  intro i h j k
  obtain ⟨ha,he⟩ := mem_filter.mp h
  obtain ⟨hb',hf⟩ := mem_filter.mp k
  exact hi (mem_range.mp ha) (mem_range.mp hb') (he.trans hf.symm)

end FormalDerivativeCollatz.Coupling
