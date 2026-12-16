import FormalDerivativeCollatz.CoupledCutStop

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {k m n d y : ℕ}

theorem keeps_cut_next (h : ∀ t, 2^a t*x (t+1) = 3*x t+1) :
    keepsCut x a y k (m+1) ↔
      2^(∑ j ∈ range m, a j)*(3*x m+1) ≤ 3^m*(2^k*(3*y+1)) := by
  unfold keepsCut
  rw [sum_range_succ,pow_add 2,mul_assoc (2^_) (2^a m),h,pow_succ' 3,
    mul_assoc 3 (3^m)]
  exact ⟨fun h₁ => Nat.le_of_mul_le_mul_left h₁ (by decide : 0 < 3),
    fun h₁ => Nat.mul_le_mul_left 3 h₁⟩

/-- Recenter the last successful comparison at the odd point after
    the destination. The exponent n is one less than the stopping depth. -/
theorem cut_window_iff (h : ∀ t, 2^a t*x (t+1) = 3*x t+1) :
    (keepsCut x a (x d) k (n+1) ∧ ¬ keepsCut x a (x d) k (n+1+1)) ↔
      2^(∑ j ∈ range (n+1), a j)*x (n+1) ≤ 2^(k+a d)*(3^n*x (d+1)) ∧
      3*(2^(k+a d)*(3^n*x (d+1))) < 2^(∑ j ∈ range (n+1), a j)*(3*x (n+1)+1) := by
  have he : 3^(n+1)*(2^k*(3*x d+1)) = 3*(2^(k+a d)*(3^n*x (d+1))) := by
    rw [← h d,pow_add 2,pow_succ 3]
    ring
  rw [keeps_cut_next h (m := n+1),not_le,keepsCut,he]
  exact and_congr ⟨fun h₁ => Nat.le_of_mul_le_mul_left h₁ (by decide : 0 < 3),
    fun h₁ => Nat.mul_le_mul_left 3 h₁⟩ Iff.rfl

/-- A strict window forces at least two extra binary places.
    The uncovered remainder is positive and less than one third. -/
theorem cut_strict_bits {s b u v : ℕ} (hl : 2^s*u < 2^b*v)
    (hu : 3*(2^b*v) < 2^s*(3*u+1)) :
    ∃ t : ℕ, 2 ≤ t ∧ s = b+t ∧ 2^t*u < v ∧ 3*v+1 ≤ 2^t*(3*u+1) := by
  have hb : b < s := by
    by_contra! hn
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
    rw [hr,pow_add,mul_assoc (2^s) (2^r)] at hl hu
    have hm := (Nat.mul_lt_mul_left (by positivity : 0 < 2^s)).mp hl
    rw [mul_left_comm 3 (2^s)] at hu
    have hg := (Nat.mul_lt_mul_left (by positivity : 0 < 2^s)).mp hu
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hb.le
  rw [ht,pow_add,mul_assoc (2^b) (2^t)] at hl hu
  rw [mul_left_comm 3 (2^b)] at hu
  have h₁ := (Nat.mul_lt_mul_left (by positivity : 0 < 2^b)).mp hl
  have h₂ := (Nat.mul_lt_mul_left (by positivity : 0 < 2^b)).mp hu
  refine ⟨t,?_,ht,h₁,h₂⟩
  by_contra! hn
  have : t = 1 := by omega
  rw [this,pow_one] at h₁ h₂
  omega

end FormalDerivativeCollatz.Coupling
