import FormalDerivativeCollatz.PairDual
import FormalDerivativeCollatz.PairWindowOrder

/-! Weighted error observations, compared without any restriction on
the number of nonzero positions. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {u c d : ℕ → ℕ} {n : ℕ}

theorem PairSteps.readout (hu : PairSteps u) (c : ℕ → ℕ) (n k : ℕ) :
    8*shiftedTotal u c n (k+1) = 9*shiftedTotal u c n k + shiftedTotal (pairBit u) c n k := by
  unfold shiftedTotal
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show k+1+i = k+i+1 by omega,mul_left_comm 8,(hu.bit _).1,mul_add,mul_left_comm]

theorem PairSteps.total_cap (hu : PairSteps u) (hc : ∀ i < n, c i ≤ 8) (k : ℕ) :
    shiftedTotal u c n k + 64*u k ≤ 64*u (k+n) := by
  induction n with
  | zero => simp [shiftedTotal]
  | succ n ih =>
    have hh := ih (fun i hi => hc i (by omega))
    have hl := (hu (k+n)).1
    have ht := Nat.mul_le_mul_right (u (k+n)) (hc n (by omega))
    have he : shiftedTotal u c (n+1) k = shiftedTotal u c n k + c n*u (k+n) :=
      sum_range_succ _ _
    rw [he,← add_assoc k n 1]
    omega

theorem PairSteps.readout_mod (hu : PairSteps u) {k r : ℕ}
    (he : ∀ j < r, shiftedTotal (pairBit u) c n (k+j) = shiftedTotal (pairBit u) d n (k+j)) :
    shiftedTotal u c n k ≡ shiftedTotal u d n k [MOD 8^r] := by
  induction r generalizing k with
  | zero => simp only [pow_zero,Nat.ModEq,Nat.mod_one]
  | succ r ih =>
    have ht := ih (k := k+1) (fun j hj => by
      rw [add_assoc,add_comm 1 j]; exact he _ (by omega))
    have hm := ht.mul_left' 8
    rw [hu.readout,hu.readout,show shiftedTotal (pairBit u) c n k =
      shiftedTotal (pairBit u) d n k from he 0 (by omega),← pow_succ'] at hm
    exact modEq_of_mul_left_cancel ((show Nat.Coprime 9 8 by decide).pow_right _)
      (Nat.ModEq.add_right_cancel' _ hm)

end FormalDerivativeCollatz
