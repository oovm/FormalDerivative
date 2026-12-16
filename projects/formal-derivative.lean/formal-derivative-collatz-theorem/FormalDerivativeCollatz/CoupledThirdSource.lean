import FormalDerivativeCollatz.CoupledSegmentLow

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- Extending the initial even run after one odd step preserves the
    next odd point and the entire rest of its odd orbit. -/
theorem third_extend_step {v z a : ℕ} (he : 2^a*z = 3*v+1) :
    2^(a+2)*z = 3*(4*v+1)+1 := by
  rw [pow_add,mul_right_comm,he]
  ring

/-- The exact signed margin in the upper inequality is multiplied by four.
    This remains valid in the sharp equality case. -/
theorem third_extend_cut {v y k : ℕ} (hl : 2^k*y < v)
    (hu : 3*v+1 ≤ 2^k*(3*y+1)) :
    2^(k+2)*y < 4*v+1 ∧ 3*(4*v+1)+1 ≤ 2^(k+2)*(3*y+1) := by
  rw [pow_add,mul_right_comm,mul_right_comm (2^k) (2^2) (3*y+1)]
  norm_num
  omega

theorem third_extend_loss {v y : ℕ} (hy : 0 < y) (h : dyadLoss v y = 1) :
    dyadLoss (4*v+1) y = 1 := by
  obtain ⟨k,_,hl,hu⟩ := (lag_loss_nat hy).mp h
  exact (lag_loss_nat hy).mpr ⟨k+2,by omega,third_extend_cut hl hu⟩

/-- No nonempty finite fibre: keep every odd input after the first one,
    and preserve the loss against the prescribed terminal input. -/
theorem third_source_unbounded {x a : ℕ → ℕ} {d : ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (_hd : 0 < d) (hc : dyadLoss (x 0) (x d) = 1) (B : ℕ) :
    ∃ v b : ℕ, B < v ∧ Odd v ∧ 2^b*x 1 = 3*v+1 ∧ dyadLoss v (x d) = 1 := by
  have hy : 0 < x d := by have := Nat.odd_iff.mp (ho d); omega
  have hx : 0 < x 0 := by have := Nat.odd_iff.mp (ho 0); omega
  induction B with
  | zero => exact ⟨x 0,a 0,hx,ho 0,h 0,hc⟩
  | succ B ih =>
    obtain ⟨v,b,hv,_,he,hl⟩ := ih
    refine ⟨4*v+1,b+2,by omega,Nat.odd_iff.mpr (by omega),third_extend_step he,?_⟩
    exact third_extend_loss hy hl

/-- Removing the last two binary digits when the first odd step divided
    at least three times. An odd reference cannot land on the new cut. -/
theorem third_shorten {v z a y k : ℕ}
    (he : 2^(a+3)*z = 3*v+1) (hl : 2^(k+3)*y < v)
    (hu : 3*v+1 ≤ 2^(k+3)*(3*y+1)) :
    ∃ w : ℕ, Odd w ∧ v = 4*w+1 ∧ 2^(a+1)*z = 3*w+1 ∧
      2^(k+1)*y < w ∧ 3*w+1 ≤ 2^(k+1)*(3*y+1) := by
  rw [show a+3 = a+1+2 by omega,pow_add,mul_right_comm] at he
  rw [show k+3 = k+1+2 by omega,pow_add,mul_right_comm] at hl hu
  have ha : 2^(a+1)*z = 2*(2^a*z) := by rw [pow_succ',mul_assoc]
  have hk : 2^(k+1)*y = 2*(2^k*y) := by rw [pow_succ',mul_assoc]
  norm_num at he hl hu
  refine ⟨v/4,Nat.odd_iff.mpr ?_,?_⟩ <;> omega

end FormalDerivativeCollatz.Coupling
