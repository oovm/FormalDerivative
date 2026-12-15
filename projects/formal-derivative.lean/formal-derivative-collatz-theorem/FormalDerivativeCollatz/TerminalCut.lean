import FormalDerivativeCollatz.TerminalDigit
import FormalDerivativeCollatz.MarkedPrefix
import FormalDerivativeCollatz.BlockCount
import FormalDerivativeCollatz.OddDeterminism

/-! With enough input precision, crossing the first exponent period
detects a hit on the original orbit, not on the comparison orbit. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem terminal_at_value {w : List ℕ} {A r z b : ℕ} (hw : ∀ a ∈ w, 0 < a)
    (he : terminalBase w A = 2^w.sum*z) :
    TerminalAbove w A r b ↔ 2 < b ∧ z < 2^b ∧ 2^b ≡ z [MOD 3^(w.length+r+1)] := by
  rw [terminal_above_iff hw,he,pow_add 2 w.sum b]
  constructor
  · rintro ⟨hb,hl,hm⟩
    exact ⟨hb,Nat.lt_of_mul_lt_mul_left hl,
      modEq_of_mul_left_cancel ((coprime_two_pow_three w.sum).pow_right _) hm⟩
  · rintro ⟨hb,hl,hm⟩
    exact ⟨hb,Nat.mul_lt_mul_of_pos_left hl (Nat.two_pow_pos _),hm.mul_left _⟩

theorem terminal_period_cut {w : List ℕ} {A r z b : ℕ} (hw : ∀ a ∈ w, 0 < a)
    (he : terminalBase w A = 2^w.sum*z) (hz : 4 ≤ z) (hu : z < 3^(w.length+r+1))
    (hb : LeastTerminal w A r b) :
    2*3^(w.length+r) < b ↔ ∃ a : ℕ, z = 2^a := by
  obtain ⟨_,hl,hm⟩ := (terminal_at_value hw he).mp hb.1
  constructor
  · intro ht
    let d := b-2*3^(w.length+r)
    have hd : d+2*3^(w.length+r) = b := by unfold d; omega
    have ht' := ((ternary_power_gap (w.length+r) d _).mpr (dvd_refl _))
    rw [hd] at ht'
    have hg := ht'.symm.trans hm
    have hle : 2^d ≤ z := by
      by_contra! h
      have h₂ : 2 < d := by
        by_contra! h'
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h'
        omega
      have := hb.2 d ((terminal_at_value hw he).mpr ⟨h₂,h,hg⟩)
      have : 0 < 2*3^(w.length+r) := by positivity
      omega
    refine ⟨d,?_⟩
    rw [Nat.ModEq,Nat.mod_eq_of_lt (hle.trans_lt hu),Nat.mod_eq_of_lt hu] at hg
    exact hg.symm
  · rintro ⟨a,rfl⟩
    have ha : 0 < a := by by_contra! h; rw [show a = 0 by omega] at hz; norm_num at hz
    have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hab.le
    rw [hd] at hm
    have := Nat.le_of_dvd (by omega : 0 < d) ((ternary_power_gap _ _ _).mp hm)
    omega

theorem terminal_period_hit {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {l r b : ℕ} (hs : x 0 + 1 ≤ 2^l*3^r)
    (hb : LeastTerminal (branchBlock a 0 l) (x 0) r b) :
    2*3^(l+r) < b ↔ x (l+1) = 1 := by
  have hw := realizes_pos_of_odd _ _ (ho 0) (realizes_branchBlock x a h ho 0 l)
  have he : terminalBase (branchBlock a 0 l) (x 0) =
      2^(branchBlock a 0 l).sum*(3*x l+1) := by
    unfold terminalBase terminalMark
    rw [branchBlock_length,branchBlock_sum_zero,← markedOffset_eq_weight,pow_succ]
    rw [mul_add,mul_one,mul_left_comm _ 3 (x l),orbit_offset h l]; ring
  have ht := (shifted_orbit_envelope x a h ho l l le_rfl).trans (Nat.mul_le_mul_left _ hs)
  rw [← mul_assoc,mul_comm (3^l) (2^l),mul_assoc,← pow_add] at ht
  have hle := Nat.le_of_mul_le_mul_left ht (Nat.two_pow_pos _)
  have hp := Nat.odd_iff.mp (ho l)
  have hu : 3*x l+1 < 3^((branchBlock a 0 l).length+r+1) := by
    rw [branchBlock_length,pow_succ]; omega
  have hcut := terminal_period_cut hw he (by omega) hu hb
  rw [branchBlock_length] at hcut
  rw [hcut]
  constructor
  · rintro ⟨d,hd⟩
    exact odd_successor_unique (b := a l) (d := d) (ho _) (by decide : Odd 1)
      (by rw [h,hd,mul_one])
  · intro h₁
    exact ⟨a l,by rw [← h l,h₁,mul_one]⟩

end FormalDerivativeCollatz
