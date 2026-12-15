import FormalDerivativeCollatz.TerminalLift
import FormalDerivativeCollatz.MarkedPrefix
import FormalDerivativeCollatz.OddDeterminism

/-! Any finite odd itinerary, including a prescribed ternary initial
class, can terminate at one for the first time on the next odd step. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem word_before_first_one {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    (r z B : ℕ) : ∃ x a : ℕ → ℕ,
    (∀ i, 2^a i*x (i+1) = 3*x i+1) ∧ (∀ i, Odd (x i)) ∧
    B < x 0 ∧ x 0 ≡ z [MOD 3^r] ∧ branchBlock a 0 w.length = w ∧
    B < a w.length ∧ (∀ i ≤ w.length, x i ≠ 1) ∧ x (w.length+1) = 1 := by
  obtain ⟨n,b,hn,hb,hm,ho,hr,he⟩ := terminal_lift hw (y := 1) (by decide)
    (by decide) r z (B+2)
  obtain ⟨x,a,rfl,h,hx⟩ := odd_orbit_exists ho
  have hw' := realizes_word_unique_of_odd _ _ _ ho
    (realizes_branchBlock x a h hx 0 (w.length+1)) hr (by simp)
  rw [branchBlock_snoc,zero_add] at hw'
  have part := List.append_inj hw' (branchBlock_length a 0 w.length)
  have ha : a w.length = b := by simpa using part.2
  have endpoint (i k : ℕ) : iterate (branchBlock a i k) (x i) = x (i+k) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [branchBlock,iterate_cons,← h i,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
        ih,show i+1+k = i+(k+1) by omega]
  have hend := endpoint 0 (w.length+1)
  rw [branchBlock_snoc,zero_add,hw',he,zero_add] at hend
  refine ⟨x,a,h,hx,by omega,hm,part.1,by omega,?_,hend.symm⟩
  intro i hi hit
  have hv := odd_hit_persists h hx hit (w.length-i)
  rw [Nat.add_sub_of_le hi] at hv
  have hf := h w.length
  rw [← hend,hv,ha,mul_one] at hf
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ b by omega)
  omega

end FormalDerivativeCollatz
