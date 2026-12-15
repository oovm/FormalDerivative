import FormalDerivativeCollatz.CoupledMergeRatio
import FormalDerivativeCollatz.JoinPhase

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real
noncomputable section

/-- Exact accumulated error of the affine branch relative to its input slope. -/
def pathError (x t : ℕ) : ℝ :=
  t * log 2 + log (shortcut^[t] x) - (log x + (oddSteps t x : ℝ) * log 3)

theorem pathError_sum {x : ℕ} (hx : 0 < x) (t : ℕ) :
    pathError x t = ∑ j ∈ range t, log (1 + tickError (shortcut^[j] x)) := by
  have h := congrArg log (shortcut_residue_product hx t)
  have hp : 0 < (shortcut^[t] x:ℝ) := by exact_mod_cast shortcut_pos_iterate hx t
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_prod (fun j _ => (add_pos_of_pos_of_nonneg zero_lt_one
      (tickError_bounds (shortcut^[j] x)).1).ne')] at h
  exact h

theorem pathError_between {x : ℕ} (hx : 0 < x) (t : ℕ) :
    0 ≤ pathError x t ∧
    pathError x t ≤ (∑ j ∈ range t, (shortcut^[j] x:ℝ)⁻¹) / 3 := by
  rw [pathError_sum hx,Finset.sum_div]
  constructor
  · exact sum_nonneg (fun j _ => Real.log_nonneg (le_add_of_nonneg_right (tickError_bounds _).1))
  · apply sum_le_sum
    intro j _
    obtain ⟨ha,hb⟩ := tickError_bounds (shortcut^[j] x)
    have hc := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one ha)
    linarith

theorem pathError_high {x t H : ℕ} (hh : 0 < H) (hx : 0 < x)
    (hi : ∀ j < t, H ≤ shortcut^[j] x) :
    pathError x t ≤ (t:ℝ)/(3*H) := by
  have he : (∑ j ∈ range t, (shortcut^[j] x:ℝ)⁻¹) ≤ ∑ _ ∈ range t, (H:ℝ)⁻¹ := by
    apply sum_le_sum
    intro j hj
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < H)
      (by exact_mod_cast hi j (mem_range.mp hj) : (H:ℝ) ≤ shortcut^[j] x)
  refine (pathError_between hx t).2.trans ((div_le_div_of_nonneg_right he (by norm_num)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]; ring)

theorem pathError_tail {x t p : ℕ} (hx : 0 < x)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t))
    (hl : ∀ j < t, 32^p ≤ shortcut^[j] x) :
    pathError x t ≤ joinError p :=
  (pathError_between hx t).2.trans (div_le_div_of_nonneg_right
    (prefix_reciprocal_tail hi (range t) (by exact Subset.rfl) p
      (fun j hj => hl j (mem_range.mp hj))) (by norm_num))

end

end FormalDerivativeCollatz.Coupling
