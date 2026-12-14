import FormalDerivativeCollatz.SmallerMeeting

/-! The first positive input whose endpoint is outside the two unit
phases is exactly the first nontrivial minimum of a time fiber. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem outside_exists (k : ℕ) : ∃ n : ℕ, 0 < n ∧ 2 < shortcut^[k] n := by
  induction k with
  | zero => exact ⟨3,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨n,hp,hn⟩ := ih
    exact ⟨2*n,by omega,by rw [iterate_succ_apply,show shortcut (2*n) = n by simp [shortcut]]; exact hn⟩

noncomputable def firstOutside (k : ℕ) : ℕ :=
  Nat.find (outside_exists k)

theorem firstOutside_spec (k : ℕ) :
    0 < firstOutside k ∧ 2 < shortcut^[k] (firstOutside k) :=
  Nat.find_spec (outside_exists k)

theorem firstOutside_le {k n : ℕ} (hn : 0 < n) (ht : 2 < shortcut^[k] n) :
    firstOutside k ≤ n := Nat.find_min' (outside_exists k) ⟨hn,ht⟩

theorem below_firstOutside {k m : ℕ} (hp : 0 < m) (hm : m < firstOutside k) :
    shortcut^[k] m ≤ 2 :=
  le_of_not_gt (fun h => hm.not_ge (firstOutside_le hp h))

theorem firstOutside_gt_two (k : ℕ) : 2 < firstOutside k := by
  obtain ⟨hp,hu⟩ := firstOutside_spec k
  by_contra! hl
  rcases (show firstOutside k = 1 ∨ firstOutside k = 2 by omega) with he|he <;>
    rw [he] at hu <;> have := shortcut_phases k <;> omega

theorem firstOutside_fiber (k : ℕ) :
    ¬ SmallerMeeting (firstOutside k) k ∧
    ∀ n > 2, ¬ SmallerMeeting n k → firstOutside k ≤ n := by
  constructor
  · rintro ⟨m,hp,hm,he⟩
    have hh := below_firstOutside hp hm
    rw [he] at hh
    exact (firstOutside_spec k).2.not_ge hh
  · intro n hn he
    exact firstOutside_le (by omega) (lt_of_not_ge (fun hu => he (smaller_meeting_of_unit hn hu)))

theorem firstOutside_mono : Monotone firstOutside := by
  intro k l h
  exact (firstOutside_fiber k).2 _ (firstOutside_gt_two l)
    (fun hm => (firstOutside_fiber l).1 (hm.later h))

theorem firstOutside_double (k : ℕ) : firstOutside (k+1) ≤ 2*firstOutside k := by
  have hp := firstOutside_gt_two k
  apply firstOutside_le (by omega)
  rw [iterate_succ_apply,show shortcut (2*firstOutside k) = firstOutside k by simp [shortcut]]
  exact (firstOutside_spec k).2

end FormalDerivativeCollatz
