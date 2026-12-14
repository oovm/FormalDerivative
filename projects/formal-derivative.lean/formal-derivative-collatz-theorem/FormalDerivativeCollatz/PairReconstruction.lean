import FormalDerivativeCollatz.PairDual

/-! Reconstruct the odd orbit from its paired heights. The congruence
for the first division follows from the full two-step equation. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {u : ℕ → ℕ}

private theorem pair_middle {s t b : ℕ} (hs : 0 < s) (hb : b ≤ 1)
    (he : 8*t = 9*s+b) :
    ∃ z : ℕ, Odd z ∧ 2^(1+b)*z = 3*(2*s-5)+1 ∧ 2^(2-b)*(2*t-5) = 3*z+1 := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · refine ⟨3*s-7,?_,?_,?_⟩ <;> norm_num [Nat.odd_iff] <;> omega
  · refine ⟨(3*s-7)/2,?_,?_,?_⟩ <;> norm_num [Nat.odd_iff] <;> omega

theorem PairSteps.reconstruct (hu : PairSteps u) (h0 : 0 < u 0) :
    ∃ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) ∧ (∀ i, Odd (x i)) ∧
      (∀ j, a (2*j)+a (2*j+1) = 3) ∧ pairHeight x = u ∧
      ∀ j, a (2*j) = 1+pairBit u j := by
  have hs (j : ℕ) : 0 < u j := lt_of_le_of_lt (Nat.zero_le j) (hu.growth h0 j)
  have hl (j : ℕ) : 7 ≤ u j := by
    have := hs j
    have := hu j
    have : u j < u (j+1) := by omega
    omega
  choose z hz he hf using fun j => pair_middle (hs j) (hu.bit j).2 (hu.bit j).1
  let x := fun i : ℕ => if i%2 = 0 then 2*u (i/2)-5 else z (i/2)
  let a := fun i : ℕ => if i%2 = 0 then 1+pairBit u (i/2) else 2-pairBit u (i/2)
  have xe (j : ℕ) : x (2*j) = 2*u j-5 := by simp [x]
  have xo (j : ℕ) : x (2*j+1) = z j := by
    unfold x
    rw [ite_eq_right (by omega),show (2*j+1)/2 = j by omega]
  have ae (j : ℕ) : a (2*j) = 1+pairBit u j := by simp [a]
  have ao (j : ℕ) : a (2*j+1) = 2-pairBit u j := by
    unfold a
    rw [ite_eq_right (by omega),show (2*j+1)/2 = j by omega]
  refine ⟨x,a,?_,?_,?_,?_,ae⟩
  · intro i
    obtain ⟨j,rfl|rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
    · rw [ae,xo,xe]; exact he j
    · rw [ao,xo,show 2*j+1+1 = 2*(j+1) by omega,xe]; exact hf j
  · intro i
    obtain ⟨j,rfl|rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
    · rw [xe,Nat.odd_iff]; have := hl j; omega
    · rw [xo]; exact hz j
  · intro j
    rw [ae,ao]
    have := (hu.bit j).2
    omega
  · funext j
    rw [pairHeight,xe]
    have := hl j
    omega

end FormalDerivativeCollatz
