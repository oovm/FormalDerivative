import FormalDerivativeCollatz.CoupledGainCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i j d : ℕ}

/-- Restore the exact multiplicative gain before any rounding. -/
theorem exact_gain_test (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (hp : ∀ t, 0 < x t) (i j d : ℕ) :
    lagLevel x i d < lagLevel x j d ↔
      2^(∑ t ∈ range d, a (i+t))*x (i+d)*x j <
      2^(∑ t ∈ range d, a (j+t))*x (j+d)*x i := by
  have hm {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
      binaryPhase (u*v) = binaryPhase u + binaryPhase v := by
    unfold binaryPhase
    push_cast
    rw [log_mul (by positivity) (by positivity),add_div]
  have hs (i : ℕ) : lagLevel x i d = binaryPhase (x (i+d)) - binaryPhase (x i) +
      ((∑ t ∈ range d, a (i+t) : ℕ):ℝ) := by
    unfold lagLevel
    simp_rw [fun j => lag_error_step (hp (i+j+1)) (h (i+j))]
    rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sum]
    have he := sum_range_sub (fun j => binaryPhase (x (i+j))) d
    simp only [Nat.add_zero, ← Nat.add_assoc] at he
    rw [he]
    ring
  have hi := hp i
  have hj := hp j
  have hu := hp (i+d)
  have hv := hp (j+d)
  rw [hs,hs,← lag_binary_lt (by positivity) (by positivity),hm (by positivity) hj,
    hm (by positivity) hi,lag_binary_scaled hu,lag_binary_scaled hv]
  constructor <;> intro hh <;> linarith only [hh]

/-- One additive error already gives a quantitative threshold. -/
theorem exact_gain_floor {v : ℕ} (hv : 0 < v) :
    1 / (4*(v:ℝ)) ≤ lagError v := by
  have hl := integer_log_gap (by positivity : 0 < 3*v)
    (by positivity : 0 < 3*v+1) (by omega)
  have hh : log ((3*v:ℕ):ℝ) < log ((3*v+1:ℕ):ℝ) :=
    log_lt_log (by positivity) (by exact_mod_cast (show 3*v < 3*v+1 by omega))
  rw [abs_of_neg (sub_neg.mpr hh)] at hl
  have ht : 1 / (4*(v:ℝ)) ≤ 1 / (((3*v:ℕ):ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith only [show (1:ℝ) ≤ v by exact_mod_cast hv]
  have he := ht.trans hl
  have hm : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp := lag_error_pos hv
  have hu : lagError v * log 2 = -(log ((3*v:ℕ):ℝ) - log ((3*v+1:ℕ):ℝ)) := by
    unfold lagError binaryAngle binaryPhase
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    push_cast
    rw [log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity)]
    field_simp
    ring
  rw [← hu] at he
  exact he.trans (mul_le_of_le_one_right hp.le hm)

/-- No floor or irrational approximation is needed for this comparison. -/
theorem exact_gain_low (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (hp : ∀ t, 0 < x t) (hd : 0 < d) (hw : lagLevel x i d < lagLevel x j d) :
    ∃ t < d, x (j+t) < 4*d*x i := by
  have he : lagError (x i) ≤ ∑ t ∈ range d, lagError (x (i+t)) := by
    simpa only [add_zero] using (single_le_sum (f := fun t => lagError (x (i+t)))
      (fun t _ => (lag_error_pos (hp _)).le) (mem_range.mpr hd))
  by_contra! hn
  have hi := hp i
  have hs : (∑ t ∈ range d, lagError (x (j+t))) ≤
      ∑ _t ∈ range d, 1 / (4*(d:ℝ)*x i) := by
    apply sum_le_sum
    intro t ht
    rw [lag_error_step (hp _) (h (j+t))]
    exact (odd_phase_step (hp _) (hp _) (h (j+t))).2.trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn t (mem_range.mp ht)))
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  have hf : (d:ℝ)*(1/(4*(d:ℝ)*x i)) = 1/(4*(x i:ℝ)) := by field_simp
  rw [hf] at hs
  unfold lagLevel at hw
  exact (not_lt_of_ge (hs.trans ((exact_gain_floor hi).trans he))) (lt_of_add_lt_add_left hw)

end FormalDerivativeCollatz.Coupling
