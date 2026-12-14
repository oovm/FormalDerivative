import FormalDerivativeCollatz.OutsideLag

/-! Compare successive records at their true displacement in time.
The smaller comparison input is fixed to the previous record. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false

def NextJump (k d : ℕ) : Prop :=
  firstOutside (k+d) = firstOutside (k+1) ∧
    firstOutside (k+d) < firstOutside (k+d+1)

theorem nextJump_iff_four {k d : ℕ} (hd : 0 < d) :
    NextJump k d ↔ shortcut^[k+d] (firstOutside (k+1)) = 4 := by
  unfold NextJump
  rw [firstOutside_jump]
  constructor
  · rintro ⟨he,ht⟩
    rw [← he]
    exact ht
  · intro ht
    have he := le_antisymm (firstOutside_le (firstOutside_spec (k+1)).1
      (show 2 < shortcut^[k+d] (firstOutside (k+1)) by omega))
      (firstOutside_mono (by omega : k+1 ≤ k+d))
    exact ⟨he,by rw [he,ht]⟩

theorem shortcut_before_four {v : ℕ} (hv : shortcut v = 4) : v = 8 := by
  unfold shortcut at hv
  split at hv <;> omega

theorem nextJump_iff_record_meeting {k d : ℕ} (hk : 0 < k)
    (h : firstOutside k < firstOutside (k+1)) (hd : 0 < d) :
    NextJump k d ↔ ∃ j < k,
      shortcut^[j+d] (firstOutside (k+1)) = shortcut^[j] (firstOutside k) := by
  have ha := (firstOutside_jump k).mp h
  rw [nextJump_iff_four hd]
  constructor
  · intro hb
    refine ⟨k-1,by omega,?_⟩
    have ha' : shortcut (shortcut^[k-1] (firstOutside k)) = 4 := by
      rw [← iterate_succ_apply' shortcut,show (k-1).succ = k by omega]; exact ha
    have hb' : shortcut (shortcut^[k-1+d] (firstOutside (k+1))) = 4 := by
      rw [← iterate_succ_apply' shortcut,show (k-1+d).succ = k+d by omega]; exact hb
    exact (shortcut_before_four hb').trans (shortcut_before_four ha').symm
  · rintro ⟨j,hj,he⟩
    calc
      _ = shortcut^[k-j] (shortcut^[j+d] (firstOutside (k+1))) := by
        rw [← iterate_add_apply,show k-j+(j+d) = k+d by omega]
      _ = 4 := by rw [he,← iterate_add_apply,Nat.sub_add_cancel hj.le,ha]

theorem nextJump_unique {k d e : ℕ}
    (hs : NextJump k d) (ht : NextJump k e) : d = e := by
  rcases lt_trichotomy d e with h|h|h
  · have hm := firstOutside_mono (show k+d+1 ≤ k+e by omega)
    exact ((hs.2.trans_le hm).ne (hs.1.trans ht.1.symm)).elim
  · exact h
  · have hm := firstOutside_mono (show k+e+1 ≤ k+d by omega)
    exact ((ht.2.trans_le hm).ne (ht.1.trans hs.1.symm)).elim

end FormalDerivativeCollatz
