import FormalDerivativeCollatz.TerminalAbove

/-! One extra ternary digit selects exactly one of the first three
old exponents. The selection is made using the actual additive offset. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1000000

def LeastTerminal (w : List ℕ) (A r b : ℕ) : Prop :=
  TerminalAbove w A r b ∧ ∀ d, TerminalAbove w A r d → b ≤ d

variable {w : List ℕ} {A r b : ℕ}

theorem least_terminal_exists (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) (A r : ℕ) :
    ∃ b, LeastTerminal w A r b := by
  obtain ⟨b,hb,he⟩ := least_terminal_above w hw A r
  refine ⟨b,hb,fun c hc => ?_⟩
  obtain ⟨j,rfl⟩ := (he c).mp hc
  omega

theorem terminal_digit_test (hw : ∀ a ∈ w, 0 < a) (hb : TerminalAbove w A r b)
    {u : ℕ} (he : 2^(w.sum+b) = terminalBase w A + 3^(w.length+r+1)*u) (j : ℕ) :
    TerminalAbove w A (r+1) (b+2*3^(w.length+r)*j) ↔
      (u+2^(w.sum+b)*j)%3 = 0 := by
  obtain ⟨v,hv,hm⟩ := ternary_turn_multiple (w.length+r) j
  have ht := (terminal_above_iff hw).mp hb
  have eq : 2^(w.sum+(b+2*3^(w.length+r)*j)) =
      terminalBase w A + 3^(w.length+r+1)*(u+2^(w.sum+b)*v) := by
    rw [← Nat.add_assoc,pow_add 2 (w.sum+b),hv]
    rw [mul_add, mul_one, mul_add (3^(w.length+r+1)), ← add_assoc (terminalBase w A) _ _, ← he]; ring
  rw [terminal_above_iff hw]
  have hl := ht.2.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show w.sum+b ≤ w.sum+(b+2*3^(w.length+r)*j) by omega))
  rw [and_iff_right (show 2 < b+2*3^(w.length+r)*j by have := ht.1; omega),
    and_iff_right hl,eq,← Nat.add_assoc w.length r 1,pow_succ 3 (w.length+r+1)]
  have aux (z : ℕ) : terminalBase w A + 3^(w.length+r+1)*z ≡ terminalBase w A
      [MOD 3^(w.length+r+1)*3] ↔ z%3 = 0 := by
    constructor
    · intro h
      have hh : 3^(w.length+r+1)*z ≡ 3^(w.length+r+1)*0 [MOD 3^(w.length+r+1)*3] :=
        Nat.ModEq.add_left_cancel' (terminalBase w A) (by simpa using h)
      exact (Nat.ModEq.mul_left_cancel_iff' (by positivity : (3:ℕ)^(w.length+r+1) ≠ 0)).mp hh
    · intro h
      have hh : z ≡ 0 [MOD 3] := h
      simpa using (hh.mul_left' (3^(w.length+r+1))).add_left (terminalBase w A)
  rw [aux]
  have hvj : v ≡ j [MOD 3] := hm
  rw [show (u+2^(w.sum+b)*v)%3 = (u+2^(w.sum+b)*j)%3 from
    (hvj.mul_left _).add_left _]

theorem least_terminal_digit (hw : ∀ a ∈ w, 0 < a) (hb : LeastTerminal w A r b)
    {c : ℕ} (hc : LeastTerminal w A (r+1) c) :
    ∃ j < 3, c = b+2*3^(w.length+r)*j := by
  have hsub : TerminalAbove w A r c := by
    obtain ⟨hh,n,hn,hm,he⟩ := hc.1
    exact ⟨hh,n,hn,hm.of_dvd (pow_dvd_pow 3 (by omega)),he⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (hb.2 c hsub)
  have hbd : TerminalAbove w A r (b+d) := hd ▸ hsub
  obtain ⟨j,hj⟩ := (hb.1.later_iff hw d).mp hbd
  rw [hj] at hd
  refine ⟨j,?_,hd⟩
  by_contra! hge
  let t := b+2*3^(w.length+r)*(j-3)
  have he : c = t+2*3^(w.length+(r+1)) := by
    have hj' : j = (j-3)+3 := by omega
    unfold t
    rw [hd,← Nat.add_assoc w.length r 1,pow_succ 3 (w.length+r)]
    conv_lhs => rw [hj']
    ring
  have ht : TerminalAbove w A (r+1) t := by
    obtain ⟨hl,hu,_⟩ := (terminal_above_iff hw).mp hb.1
    have hp : b ≤ t := by unfold t; omega
    refine (terminal_above_iff hw).mpr ⟨by omega,hu.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
    have hh := ((terminal_above_iff hw).mp hc.1).2.2
    rw [he,← Nat.add_assoc w.sum] at hh
    exact ((ternary_power_gap (w.length+(r+1)) (w.sum+t) _).mpr (dvd_refl _)).symm.trans hh
  have := hc.2 t ht
  have : 0 < 2*3^(w.length+(r+1)) := by positivity
  omega

end FormalDerivativeCollatz
