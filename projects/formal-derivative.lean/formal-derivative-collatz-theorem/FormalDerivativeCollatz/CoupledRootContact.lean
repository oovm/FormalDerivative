import FormalDerivativeCollatz.CoupledRootFour

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- All entries with these four low bits follow the same sharp word,
even when the following two inputs do not complete another turn. -/
theorem root_entry (d : ℕ) :
    ShadowSharp (11+16*d) 4 7 ∧ oddSteps 4 (11+16*d) = 3 ∧
    shortcut^[4] (11+16*d) = 20+27*d := by
  have h := shadow_triple (ShadowSharp.start (11+16*d))
    (by rw [iterate_zero_apply]; omega)
  have h₃ := (shortcut_lift 3 11 (2*d)).2
  rw [show 2^3*(2*d) = 16*d by ring,show shortcut^[3] 11 = 13 by decide,
    show oddSteps 3 11 = 2 by decide,show (3:ℕ)^2 = 9 by decide] at h₃
  have ho : shortcut^[3] (11+16*d) % 2 = 1 := by rw [h₃]; omega
  have hs := h.2.2.2.2.2.1
  have hh := shortcut_lift 4 11 d
  rw [show (2:ℕ)^4 = 16 by decide,show shortcut^[4] 11 = 20 by decide,
    show oddSteps 4 11 = 3 by decide,show (3:ℕ)^3 = 27 by decide] at hh
  exact ⟨hs.odd (by decide) (by decide) (by decide) ho,hh⟩

/-- The competing tail starts at 4n+2; the two short paths intersect only
at the final pair of positions. -/
theorem root_contact (d : ℕ) :
    FreshMeeting (11+16*d) 4 (46+64*d) 6 ∧ oddSteps 6 (46+64*d) = 3 := by
  have h0 : shortcut^[0] (11+16*d) = 11+16*d := rfl
  have h1 : shortcut^[1] (11+16*d) = 17+24*d := by
    rw [iterate_succ_apply',h0,shortcut]; split <;> omega
  have h2 : shortcut^[2] (11+16*d) = 26+36*d := by
    rw [iterate_succ_apply',h1,shortcut]; split <;> omega
  have h3 : shortcut^[3] (11+16*d) = 13+18*d := by
    rw [iterate_succ_apply',h2,shortcut]; split <;> omega
  have h4 : shortcut^[4] (11+16*d) = 20+27*d := by
    rw [iterate_succ_apply',h3,shortcut]; split <;> omega
  have g0 : shortcut^[0] (46+64*d) = 46+64*d := rfl
  have g1 : shortcut^[1] (46+64*d) = 23+32*d := by
    rw [iterate_succ_apply',g0,shortcut]; split <;> omega
  have g2 : shortcut^[2] (46+64*d) = 35+48*d := by
    rw [iterate_succ_apply',g1,shortcut]; split <;> omega
  have g3 : shortcut^[3] (46+64*d) = 53+72*d := by
    rw [iterate_succ_apply',g2,shortcut]; split <;> omega
  have g4 : shortcut^[4] (46+64*d) = 80+108*d := by
    rw [iterate_succ_apply',g3,shortcut]; split <;> omega
  have g5 : shortcut^[5] (46+64*d) = 40+54*d := by
    rw [iterate_succ_apply',g4,shortcut]; split <;> omega
  have g6 : shortcut^[6] (46+64*d) = 20+27*d := by
    rw [iterate_succ_apply',g5,shortcut]; split <;> omega
  have ho := (shortcut_lift 6 46 d).1
  rw [show (2:ℕ)^6 = 64 by decide,show oddSteps 6 46 = 3 by decide] at ho
  refine ⟨⟨g6.trans h4.symm,?_⟩,ho⟩
  intro i hi a ha he
  interval_cases i <;> interval_cases a <;> omega

end FormalDerivativeCollatz.Coupling
