import FormalDerivativeCollatz.Shortcut

/-! A meeting is an identity on one common progression of the parameter.
One choice of its low bit acts on both rows simultaneously. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

def AffineMeeting (x p y q : ℕ) : Prop :=
  ∃ k b : ℕ, ∀ t : ℕ, shortcut^[k] (x+p*(b+2^k*t)) = shortcut^[k] (y+q*(b+2^k*t))

variable {x y p q : ℕ}

theorem AffineMeeting.symm (h : AffineMeeting x p y q) : AffineMeeting y q x p := by
  obtain ⟨k,b,h⟩ := h
  exact ⟨k,b,fun t => (h t).symm⟩

private theorem one_bit_row (x p b k c t : ℕ) :
    shortcut (x+p*(b+2*c+2^(k+1)*t)) =
      shortcut (x+p*b) + (3^((x+p*b)%2)*p)*(c+2^k*t) := by
  rw [show x+p*(b+2*c+2^(k+1)*t) = x+p*b+2*(p*(c+2^k*t)) by ring,
    shortcut_add_pair,mul_assoc]

theorem affine_meeting_step (b : ℕ)
    (h : AffineMeeting (shortcut (x+p*b)) (3^((x+p*b)%2)*p)
      (shortcut (y+q*b)) (3^((y+q*b)%2)*q)) : AffineMeeting x p y q := by
  obtain ⟨k,c,hc⟩ := h
  refine ⟨k+1,b+2*c,fun t => ?_⟩
  rw [iterate_succ_apply,iterate_succ_apply,one_bit_row,one_bit_row]
  exact hc t

def JoinGap (d : ℕ) (e : ℤ) : Prop :=
  ∀ x y p : ℕ, Odd p → (y : ℤ) = 3^d*x + e → AffineMeeting x p y (3^d*p)

theorem JoinGap.flip {e : ℤ} (h : JoinGap 0 e) : JoinGap 0 (-e) := by
  intro x y p hp he
  simp only [pow_zero,one_mul] at he ⊢
  have hr := h y x p hp (by simp; omega)
  simpa using hr.symm

theorem choose_row_bit (x p : ℕ) (hp : Odd p) (z : ℕ) (hz : z ≤ 1) :
    ∃ b : ℕ, (x+p*b)%2 = z := by
  have := Nat.odd_iff.mp hp
  by_cases hx : x%2 = z
  · exact ⟨0,by simpa⟩
  · exact ⟨1,by rw [mul_one]; omega⟩

theorem shifted_gap {d : ℕ} {e : ℤ} (he : (y : ℤ) = 3^d*x + e) (p b : ℕ) :
    ((y+3^d*p*b : ℕ) : ℤ) = 3^d*((x+p*b : ℕ) : ℤ) + e := by
  push_cast
  rw [he]
  ring

theorem shortcut_even_linear {u : ℕ} (hu : u%2 = 0) :
    2*(shortcut u : ℤ) = u := by
  have h := twice_shortcut u
  rw [hu,pow_zero,one_mul,add_zero] at h
  exact_mod_cast h

theorem shortcut_odd_linear {u : ℕ} (hu : u%2 = 1) :
    2*(shortcut u : ℤ) = 3*u+1 := by
  have h := twice_shortcut u
  rw [hu,pow_one] at h
  exact_mod_cast h

theorem shifted_gap_parity {u v d : ℕ} {e : ℤ} (he : (v : ℤ) = 3^d*u+e) :
    (v : ℤ)%2 = ((u : ℤ)+e)%2 := by
  have hm : (3:ℤ)^d % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow (n := d))
  rw [he,Int.add_emod,Int.mul_emod,hm,one_mul,Int.emod_emod,← Int.add_emod]

end FormalDerivativeCollatz
