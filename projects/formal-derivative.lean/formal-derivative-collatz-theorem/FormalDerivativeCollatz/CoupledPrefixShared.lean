import FormalDerivativeCollatz.CoupledPrefixScale

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i d e k l : ℕ} {ε : ℝ}

/-- Both endpoints are truncations of the same integer. Subtracting
    the two phase identities removes the early part of the orbit. -/
theorem shared_prefix_gap (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (hd : d < e)
    (hu : x i / 2^k = x (i+d)) (hv : x i / 2^l = x (i+e)) :
    ∃ z : ℤ, |(z:ℝ) - (↑(e-d) : ℝ)*binaryAngle| <
      (∑ j ∈ range (e-d), lagError (x (i+d+j))) +
        2/(x (i+d):ℝ) + 2/(x (i+e):ℝ) := by
  obtain ⟨s,hs,_⟩ := lag_common_lift h hp (i+d) (e-d)
  rw [add_assoc,Nat.add_sub_of_le hd.le] at hs
  unfold lagLevel at hs
  obtain ⟨hl,hr⟩ := lag_prefix_width (hp _) hu
  obtain ⟨hl',hr'⟩ := lag_prefix_width (hp _) hv
  have hn : 0 ≤ ∑ j ∈ range (e-d), lagError (x (i+d+j)) :=
    sum_nonneg (fun j _ => (lag_error_pos (hp _)).le)
  refine ⟨s+(k:ℤ)-l,?_⟩
  rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast,abs_lt]
  constructor <;> linarith only [hs,hl,hr,hl',hr',hn]

/-- A small visit is forced between the two endpoints, including
    both of them. This works in either order of the two truncations. -/
theorem shared_prefix_valley (h : ∀ j, 2^a j*x (j+1) = 3*x j+1)
    (hp : ∀ j, 0 < x j) (hd : d < e)
    (hg : ∀ z : ℤ, ε ≤ |(z:ℝ) - (↑(e-d) : ℝ)*binaryAngle|)
    (hu : x i / 2^k = x (i+d)) (hv : x i / 2^l = x (i+e)) :
    ∃ j, i+d ≤ j ∧ j ≤ i+e ∧ ε * x j < (↑(e-d) : ℝ)+4 := by
  obtain ⟨z,hz⟩ := shared_prefix_gap h hp hd hu hv
  have hde : i+d ≤ i+e := by omega
  obtain ⟨j,hj,hm⟩ := exists_min_image (Icc (i+d) (i+e)) x
    ⟨i+d,mem_Icc.mpr ⟨le_rfl,hde⟩⟩
  have hx : 0 < (x j:ℝ) := by exact_mod_cast hp _
  have hb : (∑ t ∈ range (e-d), lagError (x (i+d+t))) ≤
      ∑ _t ∈ range (e-d), 1/(x j:ℝ) := by
    apply sum_le_sum
    intro t ht
    have ht' := mem_range.mp ht
    have hle := hm (i+d+t) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [lag_error_step (hp _) (h (i+d+t))]
    exact (odd_phase_step (hp _) (hp _) (h (i+d+t))).2.trans
      (one_div_le_one_div_of_le hx (by exact_mod_cast hle))
  have hdiv (n : ℕ) (h₁ : i+d ≤ n) (h₂ : n ≤ i+e) :
      2/(x n:ℝ) ≤ 2/(x j:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hx (by exact_mod_cast hm n (mem_Icc.mpr ⟨h₁,h₂⟩))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one] at hb
  obtain ⟨hl,hr⟩ := mem_Icc.mp hj
  refine ⟨j,hl,hr,(lt_div_iff₀ hx).mp ?_⟩
  rw [add_div]
  linarith only [hg z,hz,hb,hdiv (i+d) le_rfl hde,hdiv (i+e) hde le_rfl,
    show 4/(x j:ℝ) = 2/(x j:ℝ)+2/(x j:ℝ) by ring]

end FormalDerivativeCollatz.Coupling
