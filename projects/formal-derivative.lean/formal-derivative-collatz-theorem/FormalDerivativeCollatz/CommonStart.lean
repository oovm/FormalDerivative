import FormalDerivativeCollatz.OrdinaryOrbit

/-!
# 一份无限指数表，所有前缀共用一个整数起点

清除分母后的分子满足 B(r+1) = 3 B(r) + 2^S(r)。只要求每个前缀
整除，无需再假定奇性：第 r+1 次整除自动保证第 r 个商为奇数。
-/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

def markedOffset (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => 3 * markedOffset a r + 2 ^ (∑ i ∈ range r, a i)

def CommonStart (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ r, 2 ^ (∑ i ∈ range r, a i) ∣ 3 ^ r * n + markedOffset a r

theorem orbit_offset {x a : ℕ → ℕ} (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (r : ℕ) :
    2 ^ (∑ i ∈ range r, a i) * x r = 3 ^ r * x 0 + markedOffset a r := by
  induction r with
  | zero => simp [markedOffset]
  | succ r ih =>
    rw [sum_range_succ,pow_add,mul_assoc,h,markedOffset,pow_succ]
    calc
      _ = 3 * (2 ^ (∑ i ∈ range r, a i) * x r) + 2 ^ (∑ i ∈ range r, a i) := by ring
      _ = _ := by rw [ih]; ring

theorem commonStart_iff_orbit {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    CommonStart a n ↔ ∃ x : ℕ → ℕ, x 0 = n ∧
      (∀ i, 2 ^ a i * x (i+1) = 3*x i+1) ∧ ∀ i, Odd (x i) := by
  constructor
  · intro hd
    unfold CommonStart at hd
    choose x hx using hd
    have h (i : ℕ) : 2 ^ a i * x (i+1) = 3*x i+1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (∑ j ∈ range i, a j))
      rw [← mul_assoc,← pow_add,← sum_range_succ,← hx,markedOffset,pow_succ]
      have hh := hx i
      calc
        _ = 3 * (3 ^ i * n + markedOffset a i) + 2 ^ (∑ j ∈ range i, a j) := by ring
        _ = _ := by rw [hh]; ring
    refine ⟨x,by simpa [markedOffset] using (hx 0).symm,h,fun i => ?_⟩
    have hm : 2 ∣ 3*x i+1 := by
      rw [← h]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (ha i).ne') _
    rw [Nat.odd_iff]
    omega
  · rintro ⟨x,rfl,h,_⟩ r
    exact ⟨x r,(orbit_offset h r).symm⟩

end FormalDerivativeCollatz
