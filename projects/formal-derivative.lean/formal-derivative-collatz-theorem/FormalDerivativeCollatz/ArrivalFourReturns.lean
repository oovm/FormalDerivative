import FormalDerivativeCollatz.FourReturns
import FormalDerivativeCollatz.ArrivalFuture

/-! Neither the height threshold nor the number of returns can be
fixed in advance to force a smaller hit of the reduced section. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem exact_arrival_four_returns (N B : ℕ) :
    ∃ p > B, ∃ x a : ℕ → ℕ,
      (∀ j, 2^a j*x (j+1) = 3*x j+1) ∧ (∀ j, Odd (x j)) ∧
      (∀ j < 5*p, x j < 2*3^(5*p)) ∧ 2*3^(5*p) ≤ x (5*p) ∧
      FourReturns x (5*p) N := by
  have hw : ∀ c ∈ fourWord N, 0 < c := by
    induction N with
    | zero => simp [fourWord]
    | succ n ih => simpa [fourWord] using ih
  obtain ⟨p,hp,x,a,h,ho,_,hl,hh,_,hw'⟩ :=
    exact_arrival_same_orbit hw (B+1)
  have hq := Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ 5*p by omega)
  norm_num at hq
  have ht := (mem_Ico.mp (mem_filter.mp
    (arrival_of_crossing h ho le_rfl hl hh (by omega))).1).2
  rw [← pow_succ'] at ht
  exact ⟨p,by omega,x,a,h,ho,hl,hh,four_returns_of_word h ho (by omega) ht
    (fun j hj => (hl j hj).le.trans hh) hw'⟩

end FormalDerivativeCollatz
