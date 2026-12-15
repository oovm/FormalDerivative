import FormalDerivativeCollatz.TerminalLift
import FormalDerivativeCollatz.TernaryOrder

/-! Keep a finite positive word and the input class of A modulo 3^r.
The terminal exponent has both a strict height test and an exact period. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1000000

def terminalBase (w : List ℕ) (A : ℕ) := terminalMark w + 3^(w.length+1)*A

def TerminalAbove (w : List ℕ) (A r b : ℕ) : Prop :=
  2 < b ∧ ∃ n > A, n ≡ A [MOD 3^r] ∧ Odd n ∧
    Realizes (w ++ [b]) n ∧ iterate (w ++ [b]) n = 1

variable {w : List ℕ} {A r b : ℕ}

theorem terminal_above_iff (hw : ∀ a ∈ w, 0 < a) :
    TerminalAbove w A r b ↔ 2 < b ∧ terminalBase w A < 2^(w.sum+b) ∧
      2^(w.sum+b) ≡ terminalBase w A [MOD 3^(w.length+r+1)] := by
  have hp : 0 < 3^(w.length+1) := by positivity
  have hf : (3:ℕ)^(w.length+r+1) = 3^(w.length+1)*3^r := by
    rw [← pow_add]; congr 1; omega
  rw [hf]
  unfold terminalBase
  constructor
  · rintro ⟨hb,n,hn,hm,hh⟩
    have he := (terminal_step_iff hw (by omega : 0 < b) (by decide : Odd 1)).mp hh
    rw [mul_one] at he
    rw [he]
    exact ⟨hb,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hn hp) _,
      (hm.mul_left' _).add_left _⟩
  · rintro ⟨hb,ht,hm⟩
    obtain ⟨t,he⟩ := (Nat.modEq_iff_dvd' ht.le).mp hm.symm
    have eq : 2^(w.sum+b) = terminalMark w + 3^(w.length+1)*(A+3^r*t) := by
      rw [mul_add,← mul_assoc (3^(w.length+1)) (3^r) t]
      omega
    have hl : A < A+3^r*t := by
      exact Nat.lt_of_mul_lt_mul_left (show 3^(w.length+1)*A <
        3^(w.length+1)*(A+3^r*t) by omega)
    refine ⟨hb,_,hl,by simp [Nat.ModEq],?_⟩
    exact (terminal_step_iff hw (by omega) (by decide : Odd 1)).mpr (by simpa using eq)

theorem TerminalAbove.later_iff (h : TerminalAbove w A r b)
    (hw : ∀ a ∈ w, 0 < a) (d : ℕ) :
    TerminalAbove w A r (b+d) ↔ 2*3^(w.length+r) ∣ d := by
  obtain ⟨hb,ht,he⟩ := (terminal_above_iff hw).mp h
  rw [terminal_above_iff hw,← Nat.add_assoc,← ternary_power_gap (w.length+r) (w.sum+b)]
  constructor
  · rintro ⟨_,_,hm⟩
    exact hm.trans he.symm
  · intro hm
    exact ⟨by omega,ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),hm.trans he⟩

theorem least_terminal_above (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) (A r : ℕ) :
    ∃ b, TerminalAbove w A r b ∧
      ∀ c, TerminalAbove w A r c ↔ ∃ j : ℕ, c = b + 2*3^(w.length+r)*j := by
  classical
  obtain ⟨n,c,hn,hc,hm,hh⟩ := terminal_lift hw (by decide : Odd 1) (by decide) r A (A+2)
  have ex : ∃ b, TerminalAbove w A r b := ⟨c,by omega,n,by omega,hm,hh⟩
  let b := Nat.find ex
  have hb : TerminalAbove w A r b := Nat.find_spec ex
  refine ⟨b,hb,fun d => ⟨fun hd => ?_,?_⟩⟩
  · have hl : b ≤ d := Nat.find_min' ex hd
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨j,hj⟩ := (hb.later_iff hw u).mp hd
    exact ⟨j,by rw [hj]⟩
  · rintro ⟨j,rfl⟩
    exact (hb.later_iff hw _).mpr (dvd_mul_right _ _)

end FormalDerivativeCollatz
