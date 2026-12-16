import FormalDerivativeCollatz.CoupledLossTotal

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i d : ℕ}

/-- Positive for a later larger input, negative for an earlier larger input. -/
noncomputable def netStep (x : ℕ → ℕ) (i d : ℕ) : ℤ :=
  (dyadLoss (x (i+d)) (x i) : ℤ) - dyadLoss (x i) (x (i+d))

noncomputable def netLag (x : ℕ → ℕ) (b m d : ℕ) : ℤ :=
  ∑ t ∈ range m, netStep x (b+t) d

noncomputable def netBox (x : ℕ → ℕ) (b m l n : ℕ) : ℤ :=
  ∑ t ∈ range n, netLag x b m (l+t)

/-- With both levels away from integers, crossing an integer downwards
    is exactly a strict decrease of the floor. -/
theorem net_floor_test {u v : ℝ} (hu : ∀ k : ℤ, u ≠ k) (hv : ∀ k : ℤ, v ≠ k) :
    (∃ k : ℤ, v ≤ k ∧ (k:ℝ) < u) ↔ ⌊v⌋ < ⌊u⌋ := by
  constructor
  · rintro ⟨k,hk,hl⟩
    have hm : ⌊v⌋ < k := Int.floor_lt.mpr (hk.lt_of_ne (hv k))
    exact hm.trans_le (Int.le_floor.mpr hl.le)
  intro hh
  refine ⟨⌊u⌋,(Int.floor_lt.mp hh).le,(Int.floor_le u).lt_of_ne (hu _).symm⟩

theorem net_step_floor (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hi : ∀ k : ℤ, lagLevel x i d ≠ k)
    (hj : ∀ k : ℤ, lagLevel x (i+1) d ≠ k) :
    netStep x i d = ⌊lagLevel x i d⌋ - ⌊lagLevel x (i+1) d⌋ := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  have he (t : ℕ) : lagError (x t) ≤ 1 := by
    rw [lag_error_step (hp _) (h t)]
    exact (odd_phase_step (hp t) (hp (t+1)) (h t)).2.trans
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (by exact_mod_cast (show 1 ≤ x t from hp t)) |>.trans (by norm_num))
  have ha := lag_tail_level x i d
  have hb := lag_tail_level x (i+1) d
  rw [Nat.add_right_comm i 1 d] at hb
  have hw : lagLevel x i d - lagLevel x (i+1) d =
      lagError (x i) - lagError (x (i+d)) := by
    linarith only [ha,hb,lag_tail_step x i,lag_tail_step x (i+d)]
  have hm : ⌊lagLevel x i d⌋ ≤ ⌊lagLevel x (i+1) d⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith only [hw,he i,lag_error_pos (hp (i+d))])
  have hn : ⌊lagLevel x (i+1) d⌋ ≤ ⌊lagLevel x i d⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith only [hw,he (i+d),lag_error_pos (hp i)])
  have hd := (lag_down_iff h hp i d).trans (net_floor_test hi hj)
  have hu : dyadLoss (x i) (x (i+d)) = 1 ↔ ⌊lagLevel x i d⌋ < ⌊lagLevel x (i+1) d⌋ := by
    rw [lag_up_iff h hp,← net_floor_test hj hi]
    constructor
    · rintro ⟨k,h₁,h₂⟩
      exact ⟨k,h₁.le,h₂.lt_of_ne (hj k).symm⟩
    rintro ⟨k,h₁,h₂⟩
    exact ⟨k,h₁.lt_of_ne (hi k),h₂.le⟩
  have hf := dyad_loss_one (v := x (i+d)) (hp i)
  have hg := dyad_loss_one (v := x i) (hp (i+d))
  unfold netStep
  omega

end FormalDerivativeCollatz.Coupling
