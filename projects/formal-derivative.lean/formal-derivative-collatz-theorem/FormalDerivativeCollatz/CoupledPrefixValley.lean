import FormalDerivativeCollatz.CoupledWindowScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i d k : ℕ} {ε : ℝ}

/-- A proper binary prefix, with no restriction on its discarded bits,
    carries one sign of the logarithmic error on the entire interval. -/
theorem prefix_rotation_budget (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (hd : 0 < d) (he : x i / 2^k = x (i+d)) :
    ∃ z : ℤ, 0 < z-d*binaryAngle ∧
      z-d*binaryAngle < (∑ j ∈ range d, lagError (x (i+j))) + 2/(x (i+d):ℝ) := by
  obtain ⟨s,hs,_⟩ := lag_common_lift h hp i d
  obtain ⟨hl,hu⟩ := lag_prefix_width (hp _) he
  refine ⟨s-k,?_⟩
  push_cast
  have hw := lag_tail_level x i d
  have ht := lag_tail_decreases hp (show i < i+d by omega)
  unfold lagLevel at hs hw
  constructor <;> linarith only [hs,hw,ht,hl,hu]

/-- The visit can be chosen after the start. The start is strictly
    larger than the terminal value and so cannot be the unique minimum. -/
theorem prefix_valley (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (hd : 0 < d)
    (hg : ∀ z : ℤ, 0 < z-d*binaryAngle → ε ≤ z-d*binaryAngle)
    (hk : 0 < k) (he : x i / 2^k = x (i+d)) :
    ∃ j, i < j ∧ j ≤ i+d ∧ ε * x j < d+2 := by
  obtain ⟨z,hz,hu⟩ := prefix_rotation_budget h hp hd he
  obtain ⟨j,hj,hmin⟩ := exists_min_image (Ioc i (i+d)) x
    ⟨i+d,mem_Ioc.mpr ⟨by omega,le_rfl⟩⟩
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hj
  have hend := hmin (i+d) (mem_Ioc.mpr ⟨by omega,le_rfl⟩)
  have hstart := lag_prefix_smaller (hp _) hk he
  have hx : 0 < (x j:ℝ) := by exact_mod_cast hp _
  have hb : (∑ t ∈ range d, lagError (x (i+t))) ≤ ∑ _t ∈ range d, 1/(x j:ℝ) := by
    apply sum_le_sum
    intro t ht
    have ht' := mem_range.mp ht
    have hm : x j ≤ x (i+t) := by
      by_cases ht₀ : t = 0
      · simpa [ht₀] using hend.trans hstart.le
      exact hmin _ (mem_Ioc.mpr ⟨by omega,by omega⟩)
    rw [lag_error_step (hp _) (h (i+t))]
    exact (odd_phase_step (hp _) (hp _) (h (i+t))).2.trans
      (one_div_le_one_div_of_le hx (by exact_mod_cast hm))
  have hc := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hx
    (show (x j:ℝ) ≤ x (i+d) by exact_mod_cast hend)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one] at hb
  refine ⟨j,hl,hr,(lt_div_iff₀ hx).mp ?_⟩
  rw [add_div]
  exact (hg z hz).trans_lt (hu.trans_le (add_le_add hb hc))

end FormalDerivativeCollatz.Coupling
