import FormalDerivativeCollatz.OddBoundary

/-! The two differences created by inserting an odd point between an even
pair inherit their ancestors along opposite ends of a dyadic interval. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false

noncomputable def edgeLeft (P : ℕ → Prop) (n : ℕ) : ℝ :=
  oddBit P n - orbitBit P n

noncomputable def edgeRight (P : ℕ → Prop) (n : ℕ) : ℝ :=
  oddBit P n - orbitBit P (n+1)

variable {P : ℕ → Prop}

theorem OrbitInvariant.left_even (hP : OrbitInvariant P) (k : ℕ) :
    edgeLeft P (2*k) = edgeLeft P k + pairJump P k := by
  have h := hP.left_jump k
  unfold edgeLeft
  rw [hP.double_bit]
  linarith

theorem OrbitInvariant.left_odd (hP : OrbitInvariant P) (k : ℕ) :
    edgeLeft P (2*k+1) = -pairJump P (2*k+1) := hP.right_jump k

theorem OrbitInvariant.right_even (hP : OrbitInvariant P) (k : ℕ) :
    edgeRight P (2*k) = pairJump P k := hP.left_jump k

theorem OrbitInvariant.right_odd (hP : OrbitInvariant P) (k : ℕ) :
    edgeRight P (2*k+1) = edgeRight P k - pairJump P (2*k+1) := by
  have h := hP.right_jump k
  unfold edgeRight
  rw [show 2*k+1+1 = 2*(k+1) by omega,hP.double_bit]
  linarith

theorem OrbitInvariant.left_ray (hP : OrbitInvariant P) (n r : ℕ) :
    edgeLeft P (2^r*n) = edgeLeft P n + ∑ j ∈ range r, pairJump P (2^j*n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_assoc,hP.left_even,ih,sum_range_succ,add_assoc]

theorem OrbitInvariant.right_ray (hP : OrbitInvariant P) (n r : ℕ) :
    edgeRight P (2^r*(n+1)-1) = edgeRight P n -
      ∑ j ∈ range r, pairJump P (2^(j+1)*(n+1)-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : 0 < 2^r*(n+1) := by positivity
    have he : 2^(r+1)*(n+1)-1 = 2*(2^r*(n+1)-1)+1 := by
      rw [pow_succ',mul_assoc]; omega
    rw [he,hP.right_odd,ih,sum_range_succ,he]
    ring

theorem OrbitInvariant.full_jump (hP : OrbitInvariant P) (n : ℕ) :
    orbitBit P (2*n+1) - orbitBit P (2*n) = edgeLeft P n ∧
    orbitBit P (2*n+1) - orbitBit P (2*n+2) = edgeRight P n := by
  rw [show 2*n+2 = 2*(n+1) by omega,hP.double_bit,hP.double_bit]
  exact ⟨rfl,rfl⟩

end FormalDerivativeCollatz
