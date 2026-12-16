import FormalDerivativeCollatz.CoupledLagPhase

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

noncomputable def lagLevel (x : ℕ → ℕ) (i d : ℕ) : ℝ :=
  d*binaryAngle + ∑ j ∈ range d, lagError (x (i+j))

variable {x a : ℕ → ℕ}

/-- Use the same integer translation before and after advancing the pair.
    The true additive errors, not just the branch exponents, remain. -/
theorem lag_common_lift (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (i d : ℕ) :
    ∃ s : ℤ, lagLevel x i d = binaryPhase (x (i+d)) - binaryPhase (x i) + s ∧
      lagLevel x (i+1) d = binaryPhase (3*x (i+d)+1) - binaryPhase (3*x i+1) + s := by
  let s := ∑ j ∈ range d, a (i+j)
  have ht : lagLevel x i d = binaryPhase (x (i+d)) - binaryPhase (x i) + (s:ℝ) := by
    unfold s lagLevel
    simp_rw [fun j => lag_error_step (hp (i+j+1)) (h (i+j))]
    rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sum]
    have he := sum_range_sub (fun j => binaryPhase (x (i+j))) d
    simp only [Nat.add_zero, ← Nat.add_assoc] at he
    rw [he]
    ring
  have hd : lagLevel x (i+1) d + lagError (x i) =
      lagLevel x i d + lagError (x (i+d)) := by
    have he := sum_range_succ' (fun j => lagError (x (i+j))) d
    rw [sum_range_succ] at he
    simp only [Nat.add_zero, Nat.add_right_comm i 1, ← Nat.add_assoc] at he
    unfold lagLevel
    simp only [Nat.add_right_comm i 1]
    linarith
  refine ⟨s,?_⟩
  push_cast
  unfold lagError at hd
  exact ⟨ht,by linarith⟩

theorem lag_down_iff (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (i d : ℕ) :
    dyadLoss (x (i+d)) (x i) = 1 ↔
      ∃ k : ℤ, lagLevel x (i+1) d ≤ k ∧ k < lagLevel x i d := by
  obtain ⟨s,hs,ht⟩ := lag_common_lift h hp i d
  rw [lag_loss_phase (hp _) (hp _),hs,ht]
  constructor
  · rintro ⟨k,hl,hu⟩
    refine ⟨k+s,?_⟩
    push_cast
    constructor <;> linarith
  rintro ⟨k,hl,hu⟩
  refine ⟨k-s,?_⟩
  push_cast
  constructor <;> linarith

theorem lag_up_iff (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (i d : ℕ) :
    dyadLoss (x i) (x (i+d)) = 1 ↔
      ∃ k : ℤ, lagLevel x i d < k ∧ k ≤ lagLevel x (i+1) d := by
  obtain ⟨s,hs,ht⟩ := lag_common_lift h hp i d
  rw [lag_loss_phase (hp _) (hp _),hs,ht]
  constructor <;> rintro ⟨k,hl,hu⟩ <;> refine ⟨s-k,?_⟩ <;>
    push_cast <;> constructor <;> linarith

end FormalDerivativeCollatz.Coupling
