import FormalDerivativeCollatz.TreePhase

/-! Reserve seven binary digits per inverse odd step. The remaining
height still dominates the four-fifths power throughout the band. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

def treeFloor (q r : ℕ) : ℕ := 2^(q-7*r)*3^q

theorem tree_floor_scale {q r : ℕ} (hr : 256*r ≤ q) :
    2^(7*r)*treeFloor q r = 6^q := by
  unfold treeFloor
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : 7*r ≤ q),← mul_pow]
  rfl

theorem tree_floor_large {q : ℕ} (hq : 256 ≤ q) (r : ℕ) :
    (2*q)^2 ≤ treeFloor q r ∧ 8*q ≤ treeFloor q r := by
  have aux (k : ℕ) (hk : 5 ≤ k) : (2*k)^2 ≤ 3^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ 3 k]
      nlinarith [show 5 ≤ k by assumption]
  have h := (aux q (by omega)).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^(q-7*r)))
  exact ⟨h,(show 8*q ≤ (2*q)^2 by nlinarith).trans h⟩

private theorem tree_ratio (q : ℕ) :
    2^(q/5)*6561^q ≤ 7776^q := by
  have aux (k : ℕ) : 2^k*6561^(5*k) ≤ 7776^(5*k) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) k
  have h := aux (q/5)
  calc
    _ = (2^(q/5)*6561^(5*(q/5)))*6561^(q%5) := by
      rw [mul_assoc,← pow_add,Nat.div_add_mod]
    _ ≤ 7776^(5*(q/5))*7776^(q%5) :=
      Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add,Nat.div_add_mod]

theorem tree_floor_power_gap {q r n : ℕ} (hq : 256 ≤ q) (hr : 256*r ≤ q)
    (hn : n < 2*9^q) :
    (n:ℝ)^((4:ℝ)/5) < (treeFloor q r:ℝ) := by
  have he : n^4 < (treeFloor q r)^5 := by
    refine (Nat.pow_lt_pow_left hn (by decide : 4 ≠ 0)).trans_le ?_
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2^(7*r):ℕ)^5)
    rw [← mul_pow (2^(7*r)) (treeFloor q r),tree_floor_scale hr]
    calc
      _ = 2^(35*r+4)*6561^q := by
        rw [mul_pow 2 (9^q),← pow_mul 2 (7*r) 5,← pow_mul 9 q 4,mul_comm q 4,pow_mul 9 4 q,
          show 7*r*5 = 35*r by omega,pow_add,← mul_assoc]
        rfl
      _ ≤ 2^(q/5)*6561^q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ 7776^q := tree_ratio q
      _ = _ := by rw [← pow_mul 6,mul_comm q 5,pow_mul]; rfl
  apply lt_of_not_ge
  intro h
  have hh := pow_le_pow_left₀ (by positivity) h 5
  rw [← Real.rpow_mul_natCast (by positivity),show (4:ℝ)/5*↑(5:ℕ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast] at hh
  exact he.not_ge (by exact_mod_cast hh)

theorem tree_root_block_bound {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {q r : ℕ} (hr : 256*r ≤ q) (hb : 2*x 0 < 3*treeFloor q r)
    {i : ℕ} (hi : i < q) :
    2^(7*r)*x i < 2*9^q := by
  have ht : x 0+1 ≤ 2*treeFloor q r := by omega
  have hw := (shifted_orbit_envelope x a h ho q i hi.le).trans (Nat.mul_le_mul_left _ ht)
  apply Nat.lt_of_mul_lt_mul_left (a := 2^q)
  calc
    _ = 2^(7*r)*(2^q*x i) := by ac_rfl
    _ < 2^(7*r)*(2^q*(x i+1)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)) (by positivity)
    _ ≤ 2^(7*r)*(3^q*(2*treeFloor q r)) := Nat.mul_le_mul_left _ hw
    _ = 3^q*(2*(2^(7*r)*treeFloor q r)) := by ac_rfl
    _ = _ := by
      rw [tree_floor_scale hr,mul_left_comm,← mul_pow,mul_left_comm (2^q),← mul_pow]
      norm_num

end FormalDerivativeCollatz
