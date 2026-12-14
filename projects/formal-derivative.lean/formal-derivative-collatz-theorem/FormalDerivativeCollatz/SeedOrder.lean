import FormalDerivativeCollatz.PairSeed

/-! The rounded map is strictly increasing even outside the passing
set. A common endpoint therefore aligns every common suffix. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false

theorem seedStep_strict : StrictMono seedStep := by
  intro v w h
  unfold seedStep
  omega

theorem seedPath_strict (k : ℕ) : StrictMono (fun m => seedPath m k) :=
  seedStep_strict.iterate k

theorem seedPath_concat (m i j : ℕ) :
    seedPath m (i+j) = seedPath (seedPath m i) j := by
  unfold seedPath
  rw [add_comm,Function.iterate_add_apply]

theorem seedPath_aligned {m v i j : ℕ} (he : seedPath m i = seedPath v j) (hj : i ≤ j) :
    seedPath v (j-i) = m := by
  apply (seedPath_strict i).injective
  change seedPath (seedPath v (j-i)) i = seedPath m i
  rw [← seedPath_concat,Nat.sub_add_cancel hj,he]

theorem seedPath_increasing {m : ℕ} (hm : 8 ≤ m) : StrictMono (seedPath m) := by
  have hl (i : ℕ) : 8 ≤ seedPath m i := by
    induction i with
    | zero => exact hm
    | succ i ih => rw [seedPath_step]; omega
  apply strictMono_nat_of_lt_succ
  intro i
  rw [seedPath_step]
  have := hl i
  omega

theorem seedPath_gap (m v j : ℕ) :
    9^j*(v-m-7) ≤ 8^j*(seedPath v j-seedPath m j-7) := by
  induction j with
  | zero => simp [seedPath]
  | succ j ih =>
    have ht : 9*(seedPath v j-seedPath m j-7) ≤
        8*(seedPath v (j+1)-seedPath m (j+1)-7) := by
      rw [seedPath_step,seedPath_step]
      omega
    rw [pow_succ' 9,pow_succ 8,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left 9 ih).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ ht)

end FormalDerivativeCollatz
