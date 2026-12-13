import FormalDerivativeSzpiro.MarkedSplitArch

/-! Both finite credits together still miss a linear term on actual
fourth powers. This refutes an unsigned sufficient condition only. -/

namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Filter
open scoped Classical WithZero
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem cm_fourth_double_credit_fails (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    ∃ a : K, a ≠ 0 ∧ IsCMField.complexConj K a = -a ∧
      ∀ δ C : ℝ, 0 ≤ δ → δ < 1/12 →
      ∀ᶠ n : ℕ in atTop, let z := splitCubic a n ^ 4; let u := IsCMField.complexConj K (-z);
        z ≠ 0 ∧ z ≠ 1 ∧ -z ≠ u ∧
        δ * logHeight₁ z + C + (joint z - movingSupport (-z) u) + extraContact (-z) u <
          movingRepeat (-z) u := by
  obtain ⟨a,ha,hs⟩ := cm_skew_element K
  refine ⟨a,ha,hs,fun δ C hδ hd => ?_⟩
  let B := (totalWeight K : ℝ) * Real.log 2
  let U := logHeight₁ a + logHeight₁ (-(2*a)) + 2 * B + chartRad a + chartRad (-(2*a))
  let V := 4 * (2 * logHeight₁ a + logHeight₁ (-(2*a)) + 3 * B)
  have hp : 0 < (1-12*δ) * (totalWeight K:ℝ) :=
    mul_pos (by linarith) (by exact_mod_cast totalWeight_pos K)
  have hlim : Tendsto (fun n : ℕ => (1-12*δ) * (totalWeight K:ℝ) * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hp
  filter_upwards [splitCubic_regular ha hs,eventually_ge_atTop (2:ℕ),
    hlim.eventually (eventually_gt_atTop (C + U + skewArchCost a + δ*V))] with n hr hn hlarge
  obtain ⟨hx,h1,hne⟩ := hr
  let z := splitCubic a n ^ 4
  let e := (IsCMField.complexConj K).toRingEquiv
  have hz : z ≠ 0 := pow_ne_zero _ hx
  have hreg : -z+1 ≠ 0 := by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr h1.symm
  have hg : -z ≠ e (-z) := by rw [map_neg]; exact fun h => hne (neg_injective h)
  have ht := transport_double_credit_lower e (neg_ne_zero.mpr hz) hreg hg
  rw [neg_neg] at ht
  obtain ⟨hu,hv⟩ := splitCubic_costs ha n hx
  have hc := splitCubic_signed_sum hs hn hne
  have hl : C + U + skewArchCost a + δ*V < (1-12*δ) * logHeight₁ (n:K) := by
    rw [nat_height_formula K (by omega : 0 < n),← mul_assoc (1-12*δ) (totalWeight K:ℝ)]
    exact hlarge
  refine ⟨hz,h1,hg,?_⟩
  change δ * logHeight₁ z + C + (joint z - movingSupport (-z) (e (-z))) +
    extraContact (-z) (e (-z)) < movingRepeat (-z) (e (-z))
  change traceSupport (-z) ≤ 2 * logHeight₁ (n:K) + U at hu
  change logHeight₁ z ≤ 12 * logHeight₁ (n:K) + V at hv
  change transportArch e (-z) + 3 * logHeight₁ (n:K) ≤ _ at hc
  linarith only [hl,hc,ht,hu,mul_le_mul_of_nonneg_left hv hδ]

end FormalDerivative.Szpiro.FieldProfile.Line
