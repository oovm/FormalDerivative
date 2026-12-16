import FormalDerivativeCollatz.CoupledPrefixPairs

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j r : ℕ}

/-- An odd input carries a smaller additive phase error when it is larger. -/
theorem loss_error_anti {v w : ℕ} (hw : 0 < w) (hle : w ≤ v) :
    lagError v ≤ lagError w := by
  have hv := hw.trans_le hle
  have hb : (3*(v:ℝ)+1)*w ≤ (3*(w:ℝ)+1)*v := by
    linarith only [show (w:ℝ) ≤ v by exact_mod_cast hle]
  have hn := log_le_log (by positivity) hb
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hn
  unfold lagError binaryPhase
  push_cast
  rw [sub_le_sub_iff_right,← sub_div,← sub_div,
    div_le_div_iff_of_pos_right (log_pos (by norm_num : (1:ℝ) < 2))]
  linarith only [hn]

/-- The integer in this formulation is attached to the two absolute
    times. There is no ordering assumption on the two coordinates. -/
theorem loss_cut (h : ∀ t, 2^a t*x (t+1) = 3*x t+1) (hp : ∀ t, 0 < x t)
    (hl : dyadLoss (x i) (x j) = 1) :
    ∃ z : ℤ, lagTail x i - lagTail x j < ((i:ℝ)-j)*binaryAngle-z ∧
      ((i:ℝ)-j)*binaryAngle-z ≤ lagTail x (i+1) - lagTail x (j+1) := by
  rcases le_total j i with hij|hij
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨k,hu,hv⟩ := (lag_down_iff h hp j d).mp hl
    rw [lag_tail_level,Nat.add_right_comm j 1 d] at hu
    rw [lag_tail_level] at hv
    refine ⟨k,?_⟩
    push_cast
    constructor <;> linarith
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨k,hu,hv⟩ := (lag_up_iff h hp i d).mp hl
  rw [lag_tail_level,Nat.add_right_comm i 1 d] at hv
  rw [lag_tail_level] at hu
  refine ⟨-k,?_⟩
  push_cast
  constructor <;> linarith

/-- A second crossing of the very same cut forces a reversal of sizes
    strictly inside the two aligned segments. -/
theorem loss_cut_return (hp : ∀ t, 0 < x t) (hr : 0 < r)
    (hc : lagTail x (i+r) - lagTail x (j+r) <
      lagTail x (i+1) - lagTail x (j+1)) :
    ∃ t, 0 < t ∧ t < r ∧ x (i+t) < x (j+t) := by
  by_contra! hn
  have he (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ r) :
      lagTail x (i+1) - lagTail x (j+1) ≤ lagTail x (i+t) - lagTail x (j+t) := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      rw [← add_assoc,← add_assoc]
      linarith only [ih (by omega), lag_tail_step x (i+t), lag_tail_step x (j+t),
        loss_error_anti (hp _) (hn t ht (by omega))]
  exact hc.not_ge (he r hr le_rfl)

theorem loss_cut_return_bound (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hr : 0 < r)
    (hc : lagTail x (i+r) - lagTail x (j+r) <
      lagTail x (i+1) - lagTail x (j+1)) :
    x (i+r) < 2^r*x j := by
  have hp (t : ℕ) : 0 < x t := by have := Nat.odd_iff.mp (ho t); omega
  obtain ⟨t,_,ht,hl⟩ := loss_cut_return hp hr hc
  have ha := prefix_shift_height h ho (show i+t ≤ i+r by omega)
  have hb := prefix_shift_height h ho (show j ≤ j+t by omega)
  have hh := ha.trans_lt (Nat.mul_lt_mul_of_pos_left (hl.trans_le hb) (by positivity))
  rwa [← mul_assoc,← pow_add,show i+r-(i+t)+(j+t-j) = r by omega] at hh

end FormalDerivativeCollatz.Coupling
