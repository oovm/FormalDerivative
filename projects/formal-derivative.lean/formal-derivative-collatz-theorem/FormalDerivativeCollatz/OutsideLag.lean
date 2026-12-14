import FormalDerivativeCollatz.OutsideJump

/-! Fixed entry, moving clock. The comparison input must be smaller
than the entry, and its clock is bounded by the current horizon. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false

def LagMeeting (k r : ℕ) : Prop :=
  ∃ v j : ℕ, 0 < v ∧ v < firstOutside k ∧ j ≤ k ∧
    shortcut^[j+r] (firstOutside k) = shortcut^[j] v

theorem outside_passed_iff (k r : ℕ) :
    firstOutside k < firstOutside (k+r) ↔ shortcut^[k+r] (firstOutside k) ≤ 2 := by
  constructor
  · exact below_firstOutside (firstOutside_spec k).1
  · intro he
    have hm := firstOutside_mono (Nat.le_add_right k r)
    refine lt_of_le_of_ne hm (fun hh => ?_)
    rw [hh] at he
    exact (firstOutside_spec (k+r)).2.not_ge he

theorem outside_lag_iff (k r : ℕ) :
    firstOutside k < firstOutside (k+r) ↔ LagMeeting k r := by
  rw [outside_passed_iff]
  constructor
  · intro hu
    have hp := shortcut_pos_iterate (firstOutside_spec k).1 (k+r)
    have hm := firstOutside_gt_two k
    rcases shortcut_phases k with h|h
    · by_cases he : shortcut^[k+r] (firstOutside k) = 1
      · exact ⟨1,k,by omega,by omega,le_rfl,by omega⟩
      exact ⟨2,k,by omega,hm,le_rfl,by omega⟩
    · by_cases he : shortcut^[k+r] (firstOutside k) = 1
      · exact ⟨2,k,by omega,hm,le_rfl,by omega⟩
      exact ⟨1,k,by omega,by omega,le_rfl,by omega⟩
  · rintro ⟨v,j,hv,hl,hj,he⟩
    have eq : shortcut^[k+r] (firstOutside k) = shortcut^[k] v := by
      calc
        _ = shortcut^[k-j] (shortcut^[j+r] (firstOutside k)) := by
          rw [← iterate_add_apply,show k-j+(j+r) = k+r by omega]
        _ = _ := by rw [he,← iterate_add_apply,Nat.sub_add_cancel hj]
    rw [eq]
    exact below_firstOutside hv hl

theorem plateau_excludes_smaller {k r i j v : ℕ}
    (hs : firstOutside (k+r) = firstOutside k) (hi : i ≤ j+r) (hj : j ≤ k)
    (hv : 0 < v) (he : shortcut^[i] (firstOutside k) = shortcut^[j] v) :
    firstOutside k ≤ v := by
  by_contra! hl
  have ha : shortcut^[k+r] (firstOutside k) = shortcut^[k+r-i+j] v := by
    rw [iterate_add_apply _ (k+r-i) j,← he,← iterate_add_apply,Nat.sub_add_cancel (by omega)]
  have hh := below_firstOutside hv
    (hl.trans_le (firstOutside_mono (by omega : k ≤ k+r-i+j)))
  exact (outside_passed_iff k r).mpr (ha.trans_le hh) |>.ne hs.symm

end FormalDerivativeCollatz
