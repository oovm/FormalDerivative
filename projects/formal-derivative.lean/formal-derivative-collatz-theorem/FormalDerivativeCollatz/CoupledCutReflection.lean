import FormalDerivativeCollatz.CoupledCutWindow
import FormalDerivativeCollatz.OddDeterminism

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {k n d : ℕ}

/-- Equality in the lower window means that the two first successors
    coincide. A later odd successor cannot have a factor of three. -/
theorem cut_window_equal (h : ∀ t, 2^a t*x (t+1) = 3*x t+1) (ho : ∀ t, Odd (x t))
    (he : 2^(∑ j ∈ range (n+1), a j)*x (n+1) = 2^(k+a d)*(3^n*x (d+1))) :
    n = 0 ∧ x 1 = x (d+1) := by
  cases n with
  | zero =>
    simp only [pow_zero,one_mul] at he
    exact ⟨rfl,odd_successor_unique (ho _) (ho _) he⟩
  | succ n =>
    have hd : 3 ∣ 2^(∑ j ∈ range (n+1+1), a j)*x (n+1+1) := by
      rw [he,pow_succ' 3]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    rw [sum_range_succ,pow_add,mul_assoc,h] at hd
    rcases Nat.prime_three.dvd_mul.mp hd with hd|hd
    · exact False.elim ((by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd))
    · omega

/-- Retaining the original strict lower cut bounds the reflected
    remainder in terms of the actual depth and the last valuation. -/
theorem cut_remainder_bound (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (hl : 2^k*x d < x 0) {t r : ℕ}
    (hs : ∑ j ∈ range (n+1), a j = k+a d+t)
    (hr : 3^n*x (d+1) = 2^t*x (n+1)+r) :
    2^(a d)*r < 3^n := by
  have hh (j : ℕ) : 3^j*(2^k*x d) < 2^(∑ i ∈ range j, a i)*x j := by
    induction j with
    | zero => simpa using hl
    | succ j ih =>
      rw [sum_range_succ,pow_add 2,mul_assoc (2^_) (2^a j),h,mul_add,mul_one,
        mul_left_comm (2^_) 3,pow_succ' 3,mul_assoc 3 (3^j)]
      exact (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 3)).trans_le (Nat.le_add_right _ _)
  have he : 3^(n+1)*(2^k*x d)+2^k*3^n =
      2^(∑ j ∈ range (n+1), a j)*x (n+1)+2^k*(2^(a d)*r) := by
    calc
      _ = 2^k*(3^n*(3*x d+1)) := by rw [pow_succ 3]; ring
      _ = 2^k*(2^(a d)*(3^n*x (d+1))) := by rw [← h d]; ring
      _ = _ := by rw [hr,hs,pow_add 2,pow_add 2]; ring
  apply (Nat.mul_lt_mul_left (by positivity : 0 < 2^k)).mp
  have := hh (n+1)
  omega

/-- All data refer to the same orbit. Only the first successor can
    return exactly. Otherwise the scaled terminal odd part loses a cut. -/
theorem cut_reflect (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (ho : ∀ j, Odd (x j)) (hl : 2^k*x d < x 0) (hne : x 1 ≠ x (d+1))
    (hc : keepsCut x a (x d) k (n+1)) (hf : ¬ keepsCut x a (x d) k (n+1+1)) :
    dyadLoss (3^n*x (d+1)) (x (n+1)) = 1 ∧
    ∃ t r : ℕ, 2 ≤ t ∧ 0 < r ∧ (∑ j ∈ range (n+1), a j) = k+a d+t ∧
      3^n*x (d+1) = 2^t*x (n+1)+r ∧ 3*r < 2^t ∧ 2^(a d)*r < 3^n := by
  obtain ⟨ha,hb⟩ := (cut_window_iff h).mp ⟨hc,hf⟩
  have hlt := ha.lt_of_ne (fun he => hne (cut_window_equal h ho he).2)
  obtain ⟨t,ht,hs,hu,hv⟩ := cut_strict_bits hlt hb
  have hp : 0 < x (n+1) := by have := Nat.odd_iff.mp (ho (n+1)); omega
  refine ⟨(lag_loss_nat hp).mpr ⟨t,by omega,hu,hv⟩,?_⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hu.le
  refine ⟨t,r,ht,by omega,hs,hr,?_,cut_remainder_bound h hl hs hr⟩
  rw [mul_add,mul_one,mul_left_comm (2^t) 3] at hv
  omega

end FormalDerivativeCollatz.Coupling
