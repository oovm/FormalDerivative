import FormalDerivativeCollatz.CoupledPairControl

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A two-step swap is visible at the entrance modulo four and
    at the exit modulo three, independently of all other digits. -/
theorem swap_boundary_digits {u v p q r s : ℕ}
    (hq : Odd q)
    (h₁ : 4*p = 3*u+1) (h₂ : 2*r = 3*p+1)
    (h₃ : 2*q = 3*v+1) (h₄ : 4*s = 3*q+1) :
    u % 4 = 1 ∧ v % 4 = 3 ∧ r % 3 = 2 ∧ s % 3 = 1 := by
  have := Nat.odd_iff.mp hq
  omega

/-- One common odd step transports one more ternary digit of equality
    and consumes exactly the removed binary digits at the input. -/
theorem swap_ternary_step {x y u v a l : ℕ}
    (h : 2^a*u = 3*x+1) (g : 2^a*v = 3*y+1) :
    u ≡ v [MOD 3^(l+1)] ↔ x ≡ y [MOD 3^l] := by
  have hc : Nat.Coprime (3^(l+1)) (2^a) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  constructor
  · intro he
    have hm := he.mul_left (2^a)
    rw [h,g,pow_succ'] at hm
    exact (Nat.ModEq.mul_left_cancel_iff' (by decide : (3:ℕ) ≠ 0)).mp
      (Nat.ModEq.add_right_cancel' 1 hm)
  intro he
  apply Nat.ModEq.cancel_left_of_coprime hc
  rw [h,g,pow_succ']
  exact (he.mul_left' 3).add_right 1

theorem swap_binary_step {x y u v a l : ℕ}
    (h : 2^a*u = 3*x+1) (g : 2^a*v = 3*y+1) :
    x ≡ y [MOD 2^(a+l)] ↔ u ≡ v [MOD 2^l] := by
  constructor
  · intro he
    have hm := (he.mul_left 3).add_right 1
    rw [← h,← g,pow_add] at hm
    exact (Nat.ModEq.mul_left_cancel_iff' (by positivity : (2:ℕ)^a ≠ 0)).mp hm
  intro he
  have hm := he.mul_left' (2^a)
  rw [h,g,← pow_add] at hm
  exact Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 2 3).pow_left _) (Nat.ModEq.add_right_cancel' 1 hm)

variable {x y a b : ℕ → ℕ}

/-- Exact transport in both directions through a matched block.
    It is immaterial whether the two inputs come from the same orbit. -/
theorem swap_block_digits (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (g : ∀ t, 2^b t*y (t+1) = 3*y t+1) (i j m : ℕ)
    (he : branchBlock a i m = branchBlock b j m) (l : ℕ) :
    (x i ≡ y j [MOD 2^((branchBlock a i m).sum+l)] ↔
      x (i+m) ≡ y (j+m) [MOD 2^l]) ∧
    (x (i+m) ≡ y (j+m) [MOD 3^(m+l)] ↔ x i ≡ y j [MOD 3^l]) := by
  induction m generalizing i j l with
  | zero => simp [branchBlock]
  | succ m ih =>
    rw [branchBlock,branchBlock,List.cons.injEq] at he
    have hj := g j
    rw [← he.1] at hj
    have hb := (ih (i+1) (j+1) he.2 l).1
    have ht := (ih (i+1) (j+1) he.2 (l+1)).2
    rw [show i+m.succ = i+1+m by omega,show j+m.succ = j+1+m by omega,
      branchBlock,List.sum_cons,add_assoc,show m.succ+l = m+(l+1) by omega]
    refine ⟨(swap_binary_step (h i) hj).trans hb,?_⟩
    exact ht.trans (swap_ternary_step (h i) hj)

end FormalDerivativeCollatz.Coupling
