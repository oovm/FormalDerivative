import FormalDerivativeSylvester.EulerPellReadout

/-!
# Divisibility along odd multiples of a Pell index

Writing the two coordinates as X and Y, the update by 2h+1 steps
has off-diagonal coefficients divisible by X_h.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem pell_add (s n m : ℕ) :
    let x := (pellPair s n).1
    let y := (pellPair s n).2
    let u := (pellPair s m).1
    let v := (pellPair s m).2
    let A := (s+1)*x*u+s*y*v
    let B := x*v+y*u
    pellPair s (n+m+1) = (A+s*B,A+(s+1)*B) := by
  dsimp only
  induction n with
  | zero =>
    rw [zero_add, pell_step, show pellPair s 0 = (1,1) from rfl]
    dsimp only
    congr 1 <;> ring
  | succ n ih =>
    rw [show n.succ+m+1 = (n+m+1)+1 by omega, pell_step, ih, pell_step s n]
    dsimp only
    congr 1 <;> ring

theorem pell_shift (s n h : ℕ) :
    let x := (pellPair s n).1
    let y := (pellPair s n).2
    let u := (pellPair s h).1
    let v := (pellPair s h).2
    let A := (s+1)*u^2+s*v^2
    pellPair s (n+(2*h+1)) = (x*A+2*s*y*u*v,y*A+2*(s+1)*x*u*v) := by
  dsimp only
  induction n with
  | zero =>
    rw [zero_add,two_mul,pell_add,show pellPair s 0 = (1,1) from rfl]
    dsimp only
    congr 1 <;> ring
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [Nat.succ_eq_add_one]
    rw [pell_step s (n+(2*h+1)), ih, pell_step s n]
    dsimp only
    congr 1 <;> ring

theorem pell_odd_multiple {n h : ℕ} (s : ℕ) (hd : 2*h+1 ∣ 2*n+1) :
    (pellPair s h).1 ∣ (pellPair s n).1 := by
  obtain ⟨m,hm⟩ := hd
  have ho : Odd m := (show Odd (2*n+1) from ⟨n,rfl⟩).of_dvd_nat
    (by rw [hm]; exact dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := ho
  have hn : n = h+k*(2*h+1) := by rw [hk] at hm; nlinarith
  rw [hn]
  clear hn hm hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, pell_shift]
    dsimp only
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem pell_first_large {s h : ℕ} (hs : 0 < s) (hh : 0 < h) :
    s+1 < (pellPair s h).1 := by
  have hx : ∀ n, 0 < (pellPair s n).1 := by
    intro n
    induction n with
    | zero => exact Nat.one_pos
    | succ n ih =>
      rw [pell_step]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) ih) _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [pell_step]
  dsimp only
  have := Nat.le_mul_of_pos_right (2*s+1) (hx n)
  omega

end FormalDerivativeSylvester.EulerSupplier
