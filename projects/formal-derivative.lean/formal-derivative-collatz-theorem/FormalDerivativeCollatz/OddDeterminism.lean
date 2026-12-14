import FormalDerivativeCollatz.PrimitiveCycle
import FormalDerivativeCollatz.Families

/-! 由精确奇部的唯一性，原轨道的相等点有相同的后继。
一个奇数周期只要经过 1，起点就只能是 1。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a : ℕ → ℕ}

theorem odd_successor_unique {u v b d : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ b * u = 2 ^ d * v) : u = v := by
  have eq : b = d := pow_div_odd_unique (X := 2 ^ b * u) (dvd_mul_right _ _)
    ⟨v,h⟩ (by rwa [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)])
    (by rw [h,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]; exact hv)
  subst d
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h

theorem odd_repeat_shift (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {i j : ℕ} (he : x i = x j) (k : ℕ) :
    x (i+k) = x (j+k) := by
  induction k with
  | zero => exact he
  | succ k ih =>
    exact odd_successor_unique (b := a (i+k)) (d := a (j+k)) (ho _) (ho _)
      (by rw [← add_assoc i k 1,← add_assoc j k 1,h,h,ih])

theorem odd_hit_persists (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {i : ℕ} (he : x i = 1) (k : ℕ) :
    x (i+k) = 1 := by
  induction k with
  | zero => exact he
  | succ k ih =>
    exact odd_successor_unique (b := a (i+k)) (d := 2) (ho _) (by decide : Odd 1)
      (by rw [← add_assoc i k 1,h,ih]; decide)

theorem PrimitiveCycle.start_eq_one_of_hit (c : PrimitiveCycle)
    {i : ℕ} (hi : c.x i = 1) : c.x 0 = 1 := by
  have hh (k : ℕ) : c.x (c.r * k) = c.x 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,add_comm]
      exact (odd_repeat_shift c.step c.odd c.back (c.r*k)).trans (by simpa using ih)
  have hle : i ≤ c.r * i := Nat.le_mul_of_pos_left i c.pos
  have he := odd_hit_persists c.step c.odd hi (c.r*i-i)
  rwa [Nat.add_sub_of_le hle,hh] at he

end FormalDerivativeCollatz
