import FormalDerivativeCollatz.OddClock
import Mathlib.Data.Nat.Factorization.Basic

/-! 标准的整数猜想。这里奇数一步只做 3n+1；随后各次除二都单独
占用一个时刻。从任意正整数出发先取奇部，再按每一步的真实奇部迭代。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

def ordinary (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n+1

def IntegerCollatz : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, ordinary^[k] n = 1

def OddConvergence : Prop :=
  ∀ x a : ℕ → ℕ, (∀ i, 2 ^ a i * x (i+1) = 3*x i+1) →
    (∀ i, Odd (x i)) → ∃ r, x r = 1

theorem ordinary_even_run (b n : ℕ) : ordinary^[b] (2^b * n) = n := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',mul_assoc,iterate_succ_apply]
    simpa [ordinary] using ih

theorem ordinary_hit_from_even_run (b n k : ℕ) (h : ordinary^[k] (2^b * n) = 1) :
    ∃ j ≤ k, ordinary^[j] n = 1 := by
  induction b generalizing k with
  | zero =>
    simp only [pow_zero,one_mul] at h
    exact ⟨k,le_rfl,h⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at h
    cases k with
    | zero =>
      rw [iterate_zero_apply] at h
      omega
    | succ k =>
      rw [iterate_succ_apply,show ordinary (2 * (2 ^ b * n)) = 2 ^ b * n by simp [ordinary]] at h
      obtain ⟨j,hj,he⟩ := ih k h
      exact ⟨j,by omega,he⟩

theorem odd_orbit_exists {n : ℕ} (hn : Odd n) :
    ∃ x a : ℕ → ℕ, x 0 = n ∧ (∀ i, 2 ^ a i * x (i+1) = 3*x i+1) ∧ ∀ i, Odd (x i) := by
  have step (u : ℕ) : ∃ b y : ℕ, Odd y ∧ 3*u+1 = 2 ^ b * y :=
    Nat.exists_eq_two_pow_mul_odd (by omega)
  choose b f hf hh using step
  refine ⟨fun i => f^[i] n,fun i => b (f^[i] n),rfl,?_,?_⟩
  · intro i
    dsimp only
    rw [iterate_succ_apply']
    exact (hh _).symm
  · rintro (_|i)
    · exact hn
    · dsimp only
      rw [iterate_succ_apply']
      exact hf _

theorem ordinary_reaches_odd {x a : ℕ → ℕ}
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (r : ℕ) :
    ∃ k : ℕ, ordinary^[k] (x 0) = x r := by
  induction r with
  | zero => exact ⟨0,rfl⟩
  | succ r ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨a r + (k+1),?_⟩
    rw [iterate_add_apply,iterate_succ_apply',hk,show ordinary (x r) = 3*x r+1 by
      simp [ordinary,Nat.odd_iff.mp (ho r)],← h r,ordinary_even_run]

end FormalDerivativeCollatz
