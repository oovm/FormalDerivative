import FormalDerivativeCollatz.OddDeterminism
import FormalDerivativeCollatz.OrdinaryOrbit

/-! A backward odd step with exponent at least two decreases towards its target
in forward time, including the intermediate ordinary steps. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

structure OddPreimage (x y a : ℕ) : Prop where
  odd : Odd x
  unit : x % 3 ≠ 0
  target : Odd y
  lo : 2 ≤ a
  hi : a ≤ 7
  step : 2 ^ a * y = 3*x + 1

variable {x y z a b : ℕ}

theorem OddPreimage.unique (h : OddPreimage x y a) (g : OddPreimage x z b) :
    y = z ∧ a = b := by
  have e := odd_successor_unique h.target g.target (h.step.trans g.step.symm)
  subst z
  have hy := Nat.odd_iff.mp h.target
  have hp := Nat.eq_of_mul_eq_mul_right (show 0 < y by omega) (h.step.trans g.step.symm)
  exact ⟨rfl,Nat.pow_right_injective (by decide : 1 < 2) hp⟩

theorem OddPreimage.height (h : OddPreimage x y a) : y ≤ x ∧ (1 < y → y < x) := by
  have hp := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) h.lo)
  rw [h.step] at hp
  have := Nat.odd_iff.mp h.target
  omega

private theorem ordinary_even_prefix {k d : ℕ} (hd : d ≤ k) (n : ℕ) :
    ordinary^[d] (2^k * n) = 2^(k-d) * n := by
  conv_lhs => rw [← Nat.add_sub_of_le hd, pow_add, mul_assoc, ordinary_even_run]

theorem OddPreimage.ordinary_path (h : OddPreimage x y a) :
    ordinary^[a+1] x = y ∧ ∀ j ≤ a+1, y ≤ ordinary^[j] x := by
  have he : ordinary x = 2^a * y := by simp [ordinary,Nat.odd_iff.mp h.odd,h.step]
  refine ⟨by rw [iterate_succ_apply,he,ordinary_even_run],?_⟩
  rintro (_|j) hj
  · exact h.height.1
  · rw [iterate_succ_apply,he,ordinary_even_prefix (by omega : j ≤ a)]
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem odd_preimage_pair (hy : Odd y) (hu : y % 3 ≠ 0) :
    ∃ x z a b, OddPreimage x y a ∧ OddPreimage z y b ∧ x ≠ z := by
  have hp := Nat.odd_iff.mp hy
  have hm : y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 4 ∨
      y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
  rcases hm with hm|hm|hm|hm|hm|hm
  · refine ⟨(4*y-1)/3,(16*y-1)/3,2,4,⟨?_,?_,hy,by decide,by decide,?_⟩,
      ⟨?_,?_,hy,by decide,by decide,?_⟩,?_⟩ <;> (try rw [Nat.odd_iff]) <;> omega
  · refine ⟨(8*y-1)/3,(128*y-1)/3,3,7,⟨?_,?_,hy,by decide,by decide,?_⟩,
      ⟨?_,?_,hy,by decide,by decide,?_⟩,?_⟩ <;> (try rw [Nat.odd_iff]) <;> omega
  · refine ⟨(4*y-1)/3,(64*y-1)/3,2,6,⟨?_,?_,hy,by decide,by decide,?_⟩,
      ⟨?_,?_,hy,by decide,by decide,?_⟩,?_⟩ <;> (try rw [Nat.odd_iff]) <;> omega
  · refine ⟨(8*y-1)/3,(32*y-1)/3,3,5,⟨?_,?_,hy,by decide,by decide,?_⟩,
      ⟨?_,?_,hy,by decide,by decide,?_⟩,?_⟩ <;> (try rw [Nat.odd_iff]) <;> omega
  · refine ⟨(16*y-1)/3,(64*y-1)/3,4,6,⟨?_,?_,hy,by decide,by decide,?_⟩,
      ⟨?_,?_,hy,by decide,by decide,?_⟩,?_⟩ <;> (try rw [Nat.odd_iff]) <;> omega
  · refine ⟨(32*y-1)/3,(128*y-1)/3,5,7,⟨?_,?_,hy,by decide,by decide,?_⟩,
      ⟨?_,?_,hy,by decide,by decide,?_⟩,?_⟩ <;> (try rw [Nat.odd_iff]) <;> omega

end FormalDerivativeCollatz
