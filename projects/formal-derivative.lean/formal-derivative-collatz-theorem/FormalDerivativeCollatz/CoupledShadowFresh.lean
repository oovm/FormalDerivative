import FormalDerivativeCollatz.CoupledShadowBypass

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The complete affine family, checked with independent earlier clocks. -/
theorem fresh_two_family (d : ℕ) :
    FreshMeeting (107+144*d) 4 (95+128*d) 7 ∧
      oddSteps 4 (107+144*d) = 3 ∧ oddSteps 7 (95+128*d) = 5 ∧
      shortcut^[4] (107+144*d) = 182+243*d := by
  have h0 : shortcut^[0] (107+144*d) = 107+144*d := rfl
  have h1 : shortcut^[1] (107+144*d) = 161+216*d := by
    rw [iterate_succ_apply',h0,shortcut]; split <;> omega
  have h2 : shortcut^[2] (107+144*d) = 242+324*d := by
    rw [iterate_succ_apply',h1,shortcut]; split <;> omega
  have h3 : shortcut^[3] (107+144*d) = 121+162*d := by
    rw [iterate_succ_apply',h2,shortcut]; split <;> omega
  have h4 : shortcut^[4] (107+144*d) = 182+243*d := by
    rw [iterate_succ_apply',h3,shortcut]; split <;> omega
  have g0 : shortcut^[0] (95+128*d) = 95+128*d := rfl
  have g1 : shortcut^[1] (95+128*d) = 143+192*d := by
    rw [iterate_succ_apply',g0,shortcut]; split <;> omega
  have g2 : shortcut^[2] (95+128*d) = 215+288*d := by
    rw [iterate_succ_apply',g1,shortcut]; split <;> omega
  have g3 : shortcut^[3] (95+128*d) = 323+432*d := by
    rw [iterate_succ_apply',g2,shortcut]; split <;> omega
  have g4 : shortcut^[4] (95+128*d) = 485+648*d := by
    rw [iterate_succ_apply',g3,shortcut]; split <;> omega
  have g5 : shortcut^[5] (95+128*d) = 728+972*d := by
    rw [iterate_succ_apply',g4,shortcut]; split <;> omega
  have g6 : shortcut^[6] (95+128*d) = 364+486*d := by
    rw [iterate_succ_apply',g5,shortcut]; split <;> omega
  have g7 : shortcut^[7] (95+128*d) = 182+243*d := by
    rw [iterate_succ_apply',g6,shortcut]; split <;> omega
  have hm : FreshMeeting (107+144*d) 4 (95+128*d) 7 := by
    refine ⟨g7.trans h4.symm,?_⟩
    intro i hi a ha he
    interval_cases i <;> interval_cases a <;> omega
  have ht := (shortcut_lift 4 107 (9*d)).1
  have hs := (shortcut_lift 7 95 d).1
  rw [show 2^4*(9*d) = 144*d by ring,show oddSteps 4 107 = 3 by decide] at ht
  rw [show (2:ℕ)^7 = 128 by decide,show oddSteps 7 95 = 5 by decide] at hs
  exact ⟨hm,ht,hs,h4⟩

theorem fresh_two_iff {n k t v s : ℕ} (hd : 8^k ∣ n+5) (ht : t ≤ 3*k) (ht' : 0 < t)
    (hv : v < n) :
    FreshMeeting n t v s ∧ oddSteps s v ≤ oddSteps t n+2 ↔
    t = 4 ∧ s = 7 ∧ ∃ d : ℕ, n = 107+144*d ∧ v = 95+128*d := by
  constructor
  · rintro ⟨hm,hr⟩
    obtain ⟨_,_,hs⟩ := shadow_prefix hd ht
    obtain ⟨h₁,h₂,_,h₃⟩ := fresh_two_necessary hs ht' hv hm hr
    exact ⟨h₁,h₂,h₃⟩
  · rintro ⟨rfl,rfl,d,rfl,rfl⟩
    obtain ⟨hm,h₁,h₂,_⟩ := fresh_two_family d
    exact ⟨hm,by omega⟩

theorem LeastMiss.fresh_two_height {x i : ℕ} (hx : LeastMiss x)
    (h : shortcut^[i] x % 144 = 107) : 9*x+1 ≤ 8*shortcut^[i] x := by
  let d := shortcut^[i] x / 144
  have he : shortcut^[i] x = 107+144*d := by
    have hh := Nat.mod_add_div (shortcut^[i] x) 144
    rw [h] at hh
    exact hh.symm
  have hm : shortcut^[7] (95+128*d) = shortcut^[4+i] x := by
    rw [iterate_add_apply,he]; exact (fresh_two_family d).1.1
  have := hx.common_floor (by omega : 0 < 95+128*d) hm
  omega

end FormalDerivativeCollatz.Coupling
