import FormalDerivativeCollatz.CoupledNetBlock

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {r N : ℕ}

/-- For a periodic sequence of period N, rotating the starting point
    leaves the sum over a complete period unchanged. -/
theorem net_period_rotate (f : ℕ → ℤ) (hp : ∀ i, f (i+N) = f i) (k : ℕ) :
    (∑ j ∈ range N, f (k+j)) = ∑ j ∈ range N, f j := by
  have ha := sum_range_add f k N
  rw [add_comm k N,sum_range_add] at ha
  simp only [show ∀ j, f (N+j) = f j from fun j => by rw [add_comm,hp]] at ha
  omega

/-- In a pure cycle, any complete periods in both axes cancel,
    independently of the orientation of individual losses. -/
theorem net_period_box (hx : ∀ i, x (i+N) = x i) (b l : ℕ) :
    netBox x b N l N = 0 := by
  unfold netBox netLag netStep
  rw [sum_comm]
  have hh (i : ℕ) :
      (∑ t ∈ range N, ((dyadLoss (x (b+i+(l+t))) (x (b+i)) : ℤ) -
        dyadLoss (x (b+i)) (x (b+i+(l+t))))) =
      ∑ t ∈ range N, ((dyadLoss (x (b+t)) (x (b+i)) : ℤ) -
        dyadLoss (x (b+i)) (x (b+t))) := by
    let f := fun j => ((dyadLoss (x (b+j)) (x (b+i)) : ℤ) -
      dyadLoss (x (b+i)) (x (b+j)))
    have hp (j : ℕ) : f (j+N) = f j := by
      unfold f
      rw [← add_assoc,hx]
    simpa only [f,add_assoc] using net_period_rotate f hp (i+l)
  simp_rw [hh,sum_sub_distrib]
  exact sub_eq_zero.mpr (sum_comm)

theorem net_cycle_multiples (c : PrimitiveCycle) (m b l : ℕ) :
    netBox c.x b (c.r*m) l (c.r*m) = 0 := by
  apply net_period_box
  intro i
  induction m with
  | zero => simp
  | succ k ih =>
    have ht := odd_repeat_shift c.step c.odd c.back (i+c.r*k)
    rw [Nat.mul_succ,← add_assoc,add_comm (i+c.r*k) c.r,ht,zero_add,ih]

end FormalDerivativeCollatz.Coupling
