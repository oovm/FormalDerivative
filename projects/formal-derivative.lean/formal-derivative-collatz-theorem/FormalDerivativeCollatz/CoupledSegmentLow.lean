import FormalDerivativeCollatz.CoupledSegmentDefect

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

open Topology

/-- When both segments are high, the odd-step counts cannot differ by
    a prescribed positive gap. No common orbit or matching clocks. -/
theorem segment_prefix_low {g : ℕ} (hg : 0 < g) :
    ∃ B : ℕ, ∀ x y t u k l : ℕ, 0 < x → 0 < y →
      Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t) →
      Set.InjOn (fun j => shortcut^[j] y) (Set.Iio u) →
      x / 2^k = shortcut^[t] x → y / 2^l = shortcut^[u] y →
      oddSteps u y = oddSteps t x + g →
      (∃ j ≤ t, shortcut^[j] x < B) ∨ (∃ j ≤ u, shortcut^[j] y < B) := by
  obtain ⟨ε,he,hc⟩ := lag_integer_gap hg
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 31/32)
    (by norm_num : (31:ℝ)/32 < 1)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 32⁻¹)
    (by norm_num : (32:ℝ)⁻¹ < 1)
  have ht : Tendsto (fun p : ℕ => joinError p / log 2 + 2/(32:ℝ)^p) atTop (𝓝 0) := by
    simp only [joinError,div_eq_mul_inv,← inv_pow]
    simpa only [mul_zero,zero_mul,add_zero,div_eq_mul_inv] using
      ((((h₁.const_mul 3136).mul_const 3⁻¹).mul_const (log 2)⁻¹).add (h₂.const_mul 2))
  obtain ⟨p,hp⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨32^p,?_⟩
  intro x y t u k l hx hy hix hiy hex hey hn
  by_contra! h
  have ha := segment_prefix_window hx hix h.1 hex
  have hb := segment_prefix_window hy hiy h.2 hey
  exact segment_defect_gap hn hc ha.1 hb.1 (ha.2.trans hp) (hb.2.trans hp)

end FormalDerivativeCollatz.Coupling
