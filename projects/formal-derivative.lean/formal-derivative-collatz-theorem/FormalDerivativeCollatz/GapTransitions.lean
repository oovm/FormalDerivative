import FormalDerivativeCollatz.AffineMeeting

/-! The transition rules use signed differences. All row values remain natural. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {d : ℕ} {e f : ℤ}

theorem join_gap_even (he : e = 2*f) (h : JoinGap d f) : JoinGap d e := by
  intro x y p hp hxy
  obtain ⟨b,hx⟩ := choose_row_bit x p hp 0 (by decide)
  have hs := shifted_gap hxy p b
  have hv := shifted_gap_parity hs
  have hy : (y+3^d*p*b)%2 = 0 := by omega
  apply affine_meeting_step b
  rw [hx,hy,pow_zero,one_mul,one_mul]
  apply h _ _ _ hp
  have ht := congrArg (fun z : ℤ => 3^d*z) (shortcut_even_linear hx)
  linarith [shortcut_even_linear hy]

theorem join_gap_reduce (he : e%2 = 1) (hf : 2*f = e-3^d) (h : JoinGap d f) :
    JoinGap (d+1) e := by
  intro x y p hp hxy
  obtain ⟨b,hx⟩ := choose_row_bit x p hp 1 (by decide)
  have hs := shifted_gap hxy p b
  have hv := shifted_gap_parity hs
  have hy : (y+3^(d+1)*p*b)%2 = 0 := by omega
  apply affine_meeting_step b
  rw [hx,hy,pow_one,pow_zero,one_mul,
    show 3^(d+1)*p = 3^d*(3*p) by ring]
  apply h _ _ _ ((by decide : Odd 3).mul hp)
  rw [pow_succ (3:ℤ)] at hs
  rw [show 3^d*(3*p) = 3^(d+1)*p by ring]
  have ht := congrArg (fun z : ℤ => 3^d*z) (shortcut_odd_linear hx)
  linarith [shortcut_even_linear hy]

theorem join_gap_zero_shift (hf : 2*f = 1-3^d) (h : JoinGap d f) : JoinGap d 0 := by
  intro x y p hp hxy
  obtain ⟨b,hx⟩ := choose_row_bit x p hp 1 (by decide)
  have hs := shifted_gap hxy p b
  have hv := shifted_gap_parity hs
  have hy : (y+3^d*p*b)%2 = 1 := by omega
  apply affine_meeting_step b
  rw [hx,hy,pow_one,show 3*(3^d*p) = 3^d*(3*p) by ring]
  apply h _ _ _ ((by decide : Odd 3).mul hp)
  have ht := congrArg (fun z : ℤ => 3^d*z) (shortcut_odd_linear hx)
  linarith [shortcut_odd_linear hy]

theorem join_gap_raise (he : e%2 = 1) (hf : 2*f = 3*e+1) (h : JoinGap 1 f) :
    JoinGap 0 e := by
  intro x y p hp hxy
  obtain ⟨b,hx⟩ := choose_row_bit x p hp 0 (by decide)
  simp only [pow_zero,one_mul] at hxy ⊢
  have hy : (y+p*b)%2 = 1 := by omega
  apply affine_meeting_step b
  rw [hx,hy,pow_zero,one_mul]
  apply h _ _ _ hp
  rw [pow_one]
  have hs : ((y+p*b : ℕ) : ℤ) = ((x+p*b : ℕ) : ℤ) + e := by omega
  linarith [shortcut_even_linear hx,shortcut_odd_linear hy]

theorem join_gap_same : JoinGap 0 0 := by
  intro x y p _ he
  simp only [pow_zero,one_mul,add_zero] at he ⊢
  obtain rfl : y = x := by omega
  exact ⟨0,0,fun _ => rfl⟩

theorem join_gap_one : JoinGap 0 1 :=
  join_gap_raise (f := 2) (by decide) (by decide)
    (join_gap_even (f := 1) (by decide)
      (join_gap_reduce (by decide) (by decide) join_gap_same))

end FormalDerivativeCollatz
