import FormalDerivativeRiemann.ExactGridMass

/-!
# 精确前缀结束处的绝对值尾界必发散
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {w : ι → ℂ} {d : ι → ℕ} {a : ℝ}

theorem primeCounting_succ_le_grid_mass {N : ℕ}
    (h : ∀ n, 1 ≤ n → n ≤ N → gridValue w d n = 1) :
    (Nat.primeCounting (N+1) : ℝ) ≤ 1 + ∑ i, ‖w i‖ := by
  have hs : Nat.primesLE (N+1) ⊆ insert (N+1) (Nat.primesLE N) := by
    intro p hp
    obtain ⟨hl, hp⟩ := Nat.mem_primesLE.mp hp
    by_cases he : p = N+1
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (Nat.mem_primesLE.mpr ⟨by omega, hp⟩))
  have ht := (card_le_card hs).trans (card_insert_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, Nat.add_comm (Nat.primeCounting N) 1] at ht
  exact le_trans (by exact_mod_cast ht : (Nat.primeCounting (N+1) : ℝ) ≤
    1 + (Nat.primeCounting N : ℝ)) (add_le_add_right (exact_grid_weight_lower h) _)

theorem gridTailBound_lower_of_exact {N : ℕ} (hn : 4 ≤ N+1)
    (h : ∀ n, 1 ≤ n → n ≤ N → gridValue w d n = 1) (ha : 0 < a) :
    ((N : ℝ)+1)^(1-a) * Real.log 2 / Real.log (N+1) / a ≤ gridTailBound a w N := by
  have hpi := (Chebyshev.pi_ge_of_four_le hn).trans (primeCounting_succ_le_grid_mass h)
  rw [Nat.cast_add, Nat.cast_one] at hpi
  have hn0 : 0 < (N : ℝ)+1 := by positivity
  unfold gridTailBound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpi (by positivity :
    0 ≤ ((N : ℝ)+1)^(-a) / a))
  rw [show 1-a = 1 + -a by ring, Real.rpow_add hn0, Real.rpow_one]
  exact le_of_eq (by ring)

/-- 一致于所有精确匹配前 N 格的权重；这里发散的是粗上界，不是真实误差。 -/
theorem exact_grid_tail_bound_diverges (ha : 0 < a) (hu : a < 1) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (w : ι → ℂ) (d : ι → ℕ),
      (∀ n, 1 ≤ n → n ≤ N → gridValue w d n = 1) → B ≤ gridTailBound a w N := by
  let b := (1-a)/2
  have hb : 0 < b := by unfold b; linarith
  have hlog := (isLittleO_log_rpow_atTop hb).bound (by norm_num : (0 : ℝ) < 1)
  have hpow := tendsto_rpow_atTop hb
  have hc : Tendsto (fun N : ℕ => (N : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht := (hpow.comp hc).eventually (eventually_ge_atTop (B*a/Real.log 2))
  filter_upwards [hc.eventually hlog, ht, eventually_ge_atTop 4] with N hl hN h4
  intro ι inst w d h
  refine le_trans ?_ (gridTailBound_lower_of_exact (by omega) h ha)
  have hx : 1 < (N : ℝ)+1 := by
    have h' : (4 : ℝ) ≤ N := by exact_mod_cast h4
    linarith
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hpos := Real.log_pos hx
  have hx0 : 0 < (N : ℝ)+1 := by positivity
  have hf : B*a ≤ ((N : ℝ)+1)^b * Real.log 2 := (div_le_iff₀ h2).mp hN
  rw [Real.norm_of_nonneg hpos.le, one_mul, Real.norm_of_nonneg (by positivity)] at hl
  rw [le_div_iff₀ ha, le_div_iff₀ hpos, show 1-a = b+b by unfold b; ring,
    Real.rpow_add hx0]
  exact (mul_le_mul hf hl hpos.le (by positivity)).trans_eq (by ring)

theorem balancedMu_immediate_budget_tends_to_infty (ha : 0 < a) (hu : a < 1) :
    Tendsto (fun N : ℕ => gridBudget a (balancedMu N) gridDivisor N) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [exact_grid_tail_bound_diverges ha hu B] with N h
  simp only [gridBudget, balancedMu_prefix, zero_add]
  exact h _ _ (fun _ hl hr => balancedMu_exact hl hr)

end FormalDerivativeRiemann.ClassicalZeta
