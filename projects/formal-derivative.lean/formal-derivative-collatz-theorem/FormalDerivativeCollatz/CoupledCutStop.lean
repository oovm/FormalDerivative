import FormalDerivativeCollatz.CoupledLagPacking

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A discrete test for keeping the first m steps free. The same
    source, endpoint, binary truncation and odd trajectory are retained. -/
def keepsCut (x a : ℕ → ℕ) (y k m : ℕ) : Prop :=
  3 * (2^(∑ j ∈ range m, a j) * x m) ≤ 3^m * (2^k * (3*y+1))

variable {x a : ℕ → ℕ} {y k m d : ℕ}

theorem keeps_cut_one (h : ∀ t, 2^a t*x (t+1) = 3*x t+1) :
    keepsCut x a y k 1 ↔ 3*x 0+1 ≤ 2^k*(3*y+1) := by
  simp only [keepsCut,sum_range_one,pow_one,show 2^a 0*x 1 = 3*x 0+1 from h 0]
  omega

/-- A failed comparison stays failed: restoring another unit only
    increases the normalized height. -/
theorem keeps_cut_previous (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (hc : keepsCut x a y k (m+1)) : keepsCut x a y k m := by
  unfold keepsCut at *
  rw [sum_range_succ,pow_add,mul_assoc (2^_) (2^a m),h,
    pow_succ' 3,mul_assoc 3 (3^m)] at hc
  have he := Nat.le_of_mul_le_mul_left hc (by decide : 0 < 3)
  rw [mul_add,mul_one,mul_left_comm (2^_) 3] at he
  exact (Nat.le_add_right _ _).trans he

theorem keeps_cut_end (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (hp : ∀ t, 0 < x t) (hl : 2^k*x d < x 0) :
    ¬ keepsCut x a (x d) k (d+1) := by
  have he (j : ℕ) : 3^j*x 0 ≤ 2^(∑ r ∈ range j, a r)*x j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,pow_add 2,mul_assoc (2^_) (2^a j),h,mul_add,mul_one,
        mul_left_comm (2^_) 3,pow_succ' 3,mul_assoc 3 (3^j)]
      exact (Nat.mul_le_mul_left 3 ih).trans (Nat.le_add_right _ _)
  have ha := (Nat.mul_lt_mul_of_pos_left hl (show 0 < 3^d by positivity)).trans_le (he d)
  rw [← mul_assoc] at ha
  have hb := (Nat.mul_lt_mul_right (hp d)).mp ha
  intro hc
  unfold keepsCut at hc
  rw [sum_range_succ,pow_add,mul_assoc (2^_) (2^a d),h,
    pow_succ' 3,mul_assoc 3 (3^d),← mul_assoc (3^d)] at hc
  exact (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right hb (show 0 < 3*x d+1 by omega)) (by decide : 0 < 3)).not_ge hc

theorem keeps_cut_stop (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (hp : ∀ t, 0 < x t) (hd : 0 < d) (hl : 2^k*x d < x 0)
    (hu : 3*x 0+1 ≤ 2^k*(3*x d+1)) :
    ∃ m, 0 < m ∧ m ≤ d ∧ keepsCut x a (x d) k m ∧ ¬ keepsCut x a (x d) k (m+1) := by
  classical
  let s := (range (d+1)).filter (keepsCut x a (x d) k)
  have h1 : 1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),(keeps_cut_one h).mpr hu⟩
  have hs : s.Nonempty := ⟨1,h1⟩
  let m := s.max' hs
  have hle : 1 ≤ m := le_max' s 1 h1
  obtain ⟨hm,hc⟩ := mem_filter.mp (show m ∈ s from max'_mem s hs)
  have ht := mem_range.mp hm
  refine ⟨m,hle,by omega,hc,?_⟩
  intro hh
  by_cases hmd : m = d
  · rw [hmd] at hh
    exact keeps_cut_end h hp hl hh
  have hin : m+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
  have : m+1 ≤ m := le_max' s _ hin
  omega

end FormalDerivativeCollatz.Coupling
