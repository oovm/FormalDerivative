import FormalDerivativeCollatz.FirstOutside

/-! For unrestricted integer inputs, every strict jump has the same
last endpoint. A bounded frontier gives the least nonconvergent input. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false

theorem firstOutside_jump (k : ℕ) :
    firstOutside k < firstOutside (k+1) ↔ shortcut^[k] (firstOutside k) = 4 := by
  have hp := firstOutside_spec k
  have ht : shortcut^[k+1] (firstOutside k) ≤ 2 ↔ shortcut^[k] (firstOutside k) = 4 := by
    rw [iterate_succ_apply']
    unfold shortcut at *
    split <;> omega
  rw [← ht]
  constructor
  · exact below_firstOutside hp.1
  · intro hu
    have hm := firstOutside_mono (Nat.le_succ k)
    refine lt_of_le_of_ne hm (fun he => ?_)
    rw [he] at hu
    exact (firstOutside_spec (k+1)).2.not_ge hu

theorem integerCollatz_iff_unbounded_outside :
    IntegerCollatz ↔ ∀ B : ℕ, ∃ k, B < firstOutside k := by
  rw [integerCollatz_iff_smaller_meeting]
  constructor
  · intro hall B
    induction B with
    | zero => exact ⟨0,(firstOutside_spec 0).1⟩
    | succ B ih =>
      obtain ⟨i,hi⟩ := ih
      by_cases hb : B+1 ≤ 2
      · exact ⟨i,hb.trans_lt (firstOutside_gt_two i)⟩
      obtain ⟨j,hj⟩ := hall (B+1) (by omega)
      have hm : B+1 ≤ firstOutside (max i j) := hi.trans_le (firstOutside_mono (le_max_left i j))
      refine ⟨max i j,lt_of_le_of_ne hm (fun he => ?_)⟩
      have ht := hj.later (le_max_right i j)
      rw [he] at ht
      exact (firstOutside_fiber _).1 ht
  · intro hu n hn
    obtain ⟨k,hk⟩ := hu n
    exact ⟨k,smaller_meeting_of_unit hn (below_firstOutside (by omega) hk)⟩

theorem integerCollatz_iff_cofinal_fours :
    IntegerCollatz ↔ ∀ K, ∃ k ≥ K, shortcut^[k] (firstOutside k) = 4 := by
  rw [integerCollatz_iff_unbounded_outside]
  simp_rw [← firstOutside_jump]
  constructor
  · intro hu K
    obtain ⟨j,hj⟩ := hu (firstOutside K)
    by_contra! hn
    have hle (k : ℕ) : firstOutside k ≤ firstOutside K := by
      rcases le_total k K with hk|hk
      · exact firstOutside_mono hk
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (hn k hk).trans ih
    exact hj.not_ge (hle j)
  · intro h B
    induction B with
    | zero => exact ⟨0,(firstOutside_spec 0).1⟩
    | succ B ih =>
      obtain ⟨K,hK⟩ := ih
      obtain ⟨k,hk,hs⟩ := h K
      exact ⟨k+1,lt_of_le_of_lt (Nat.succ_le_of_lt (hK.trans_le (firstOutside_mono hk))) hs⟩

end FormalDerivativeCollatz
