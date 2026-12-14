import FormalDerivativeCollatz.InverseDerivative

/-! 只讨论一条真实奇数轨道。无界偏导、偏导趋向无穷、
偏导倒数可和与轨道互异四个条件等价。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter
variable {x a : ℕ → ℕ}

theorem slope_le_endpoint (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (r : ℕ) : prefixSlope a r ≤ (x r : ℝ) := by
  have hx : 1 ≤ (x 0 : ℝ) := by
    have := Nat.odd_iff.mp (ho 0)
    exact_mod_cast (show 1 ≤ x 0 by omega)
  apply (one_le_div (prefixSlope_pos a r)).mp
  rw [normalized_prefix h]
  have hp : 0 ≤ ∑ i ∈ range r, (prefixSlope a i)⁻¹ :=
    sum_nonneg fun i _ => (inv_pos.mpr (prefixSlope_pos _ _)).le
  linarith

theorem injective_of_unbounded_slope (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hu : ∀ B : ℝ, ∃ r, B < prefixSlope a r) :
    Injective x := by
  have hi : Injective (fun k : ℕ => shortcut^[k] (x 0)) := by
    by_contra hn
    obtain ⟨B,hB⟩ := shortcut_repeat_bounded hn
    obtain ⟨r,hr⟩ := hu B
    apply hr.not_ge
    refine (slope_le_endpoint h ho r).trans ?_
    rw [← odd_clock_realization h ho r]
    exact_mod_cast hB _
  have ht : StrictMono (fun r : ℕ => ∑ i ∈ range r, a i) := by
    refine strictMono_nat_of_lt_succ fun r => ?_
    simp only [sum_range_succ]
    exact Nat.lt_add_of_pos_right (shortcut_odd_run (ho r) (h r) (ho _)).1
  intro i j he
  rw [← odd_clock_realization h ho i,← odd_clock_realization h ho j] at he
  exact ht.injective (hi he)

theorem injective_iff_inverse_slope_summable (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) :
    Injective x ↔ Summable (fun r => (prefixSlope a r)⁻¹) := by
  refine ⟨inverse_slope_summable h ho,fun hs => injective_of_unbounded_slope h ho ?_⟩
  exact fun B => ((slope_tendsto_of_summable hs).eventually (eventually_gt_atTop B)).exists

theorem injective_iff_slope_tendsto (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) :
    Injective x ↔ Tendsto (prefixSlope a) atTop atTop := by
  refine ⟨fun hi => slope_tendsto_of_summable (inverse_slope_summable h ho hi),
    fun ht => injective_of_unbounded_slope h ho ?_⟩
  exact fun B => (ht.eventually (eventually_gt_atTop B)).exists

theorem slope_unbounded_iff_tendsto (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) :
    (∀ B : ℝ, ∃ r, B < prefixSlope a r) ↔ Tendsto (prefixSlope a) atTop atTop :=
  ⟨fun hu => (injective_iff_slope_tendsto h ho).mp (injective_of_unbounded_slope h ho hu),
    fun ht B => (ht.eventually (eventually_gt_atTop B)).exists⟩

end FormalDerivativeCollatz
