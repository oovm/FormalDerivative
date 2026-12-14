import FormalDerivativeCollatz.OrdinaryResidue

/-! Compare all positive inputs in one shortcut-time fiber. The two
unit-cycle phases are represented by 1 and 2 at every time. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 750000

def SmallerMeeting (n k : ℕ) : Prop :=
  ∃ m, 0 < m ∧ m < n ∧ shortcut^[k] m = shortcut^[k] n

theorem shortcut_phases (k : ℕ) :
    (shortcut^[k] 1 = 1 ∧ shortcut^[k] 2 = 2) ∨
    (shortcut^[k] 1 = 2 ∧ shortcut^[k] 2 = 1) := by
  induction k with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    rcases ih with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> decide

theorem smaller_meeting_of_unit {n k : ℕ} (hn : 2 < n) (hu : shortcut^[k] n ≤ 2) :
    SmallerMeeting n k := by
  have hp := shortcut_pos_iterate (show 0 < n by omega) k
  rcases shortcut_phases k with h|h
  · by_cases he : shortcut^[k] n = 1
    · exact ⟨1,by omega,by omega,by omega⟩
    exact ⟨2,by omega,hn,by omega⟩
  · by_cases he : shortcut^[k] n = 1
    · exact ⟨2,by omega,hn,by omega⟩
    exact ⟨1,by omega,by omega,by omega⟩

theorem SmallerMeeting.later {n k l : ℕ} (h : SmallerMeeting n k) (hl : k ≤ l) :
    SmallerMeeting n l := by
  obtain ⟨m,hm,hlt,he⟩ := h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact ⟨m,hm,hlt,by rw [add_comm,iterate_add_apply,iterate_add_apply,he]⟩

theorem integerCollatz_iff_smaller_meeting :
    IntegerCollatz ↔ ∀ n > 2, ∃ k, SmallerMeeting n k := by
  constructor
  · intro hall n hn
    have h := hall n (by omega)
    obtain ⟨k,_,_,hk,_⟩ := ordinary_first_hit_counts (Nat.find_spec h)
      (fun _ hj => Nat.find_min h hj)
    exact ⟨k,smaller_meeting_of_unit hn (by omega)⟩
  · intro h n hn
    suffices ht : ∃ k, shortcut^[k] n = 1 by
      obtain ⟨k,hk⟩ := ht
      exact ⟨_,(shortcut_ordinary_counts n k).1.trans hk⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hl : n ≤ 2
      · rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
        · exact ⟨0,rfl⟩
        exact ⟨1,rfl⟩
      obtain ⟨k,m,hp,hm,he⟩ := h n (by omega)
      obtain ⟨t,ht⟩ := ih m hm hp
      have hh : shortcut^[t+k] n = shortcut^[k] 1 := by
        rw [iterate_add_apply,← he,← iterate_add_apply,add_comm,iterate_add_apply,ht]
      rcases shortcut_phases k with hh'|hh'
      · exact ⟨t+k,hh.trans hh'.1⟩
      exact ⟨t+k+1,by rw [iterate_succ_apply',hh,hh'.1]; rfl⟩

end FormalDerivativeCollatz
