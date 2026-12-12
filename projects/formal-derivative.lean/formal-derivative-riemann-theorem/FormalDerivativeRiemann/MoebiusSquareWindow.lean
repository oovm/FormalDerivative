import FormalDerivativeRiemann.MoebiusCorrection

/-!
# 同一组平衡权重的平方截断与离线零点检验
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem balancedMu_mass_linear (N : ℕ) :
    1 + (∑ i, ‖balancedMu N i‖) ≤ 3 * ((N : ℝ)+1) := by
  have h (i : Fin (N+1)) : ‖balancedMu N i‖ ≤
      1 + if i = Fin.last N then ((N : ℝ)+1) else 0 := by
    unfold balancedMu
    refine (norm_sub_le _ _).trans (add_le_add (norm_gridMu_le_one _) ?_)
    split
    · exact gridCorrection_linear N
    · simp
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at ht
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

def squareCutoff (N : ℕ) : ℕ := (N+1)^2 - 1

theorem balancedMu_square_tail_upper {a : ℝ} (ha : 0 < a) (N : ℕ) :
    gridTailBound a (balancedMu N) (squareCutoff N) ≤
      (3/a) * ((N : ℝ)+1) ^ (-(2*a-1)) := by
  have hc : ((squareCutoff N : ℝ)+1) = ((N : ℝ)+1)^2 := by
    have hh : squareCutoff N + 1 = (N+1)^2 := Nat.sub_add_cancel (show 1 ≤ (N+1)^2 from Nat.one_le_iff_ne_zero.mpr (by positivity))
    exact_mod_cast hh
  have hp : 0 < (N : ℝ)+1 := by positivity
  rw [gridTailBound, hc]
  refine (mul_le_mul_of_nonneg_left (balancedMu_mass_linear N)
    (by positivity : 0 ≤ (((N : ℝ)+1)^2)^(-a) / a)).trans_eq ?_
  rw [show -(2*a-1) = ((2 : ℕ) : ℝ)*(-a) + 1 by push_cast; ring,
    Real.rpow_add hp, Real.rpow_natCast_mul hp.le, Real.rpow_one]
  ring

theorem balancedMu_square_tail_tends_to_zero {a : ℝ} (ha : 1/2 < a) :
    Tendsto (fun N => gridTailBound a (balancedMu N) (squareCutoff N)) atTop (𝓝 0) := by
  have h0 : 0 < a := by linarith
  have hc : Tendsto (fun N : ℕ => (N : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hl := (tendsto_rpow_neg_atTop (by linarith : 0 < 2*a-1)).comp hc
  have ht : Tendsto (fun N : ℕ => 3/a * ((N : ℝ)+1)^(-(2*a-1))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hl.const_mul (3/a)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun N => by unfold gridTailBound; positivity) (balancedMu_square_tail_upper h0)

/-- 以同一组权重在平方尺度截断。 -/
noncomputable def muSquareWindow (a : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc (N+1) (squareCutoff N),
    (((n : ℝ)^(-a) - ((n : ℝ)+1)^(-a))/a) * ‖1 - gridValue (balancedMu N) gridDivisor n‖

theorem muSquareWindow_eq_prefix (a : ℝ) (N : ℕ) :
    muSquareWindow a N = gridPrefix a (balancedMu N) gridDivisor (squareCutoff N) := by
  apply sum_subset
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega,h2⟩
  intro n hn hn'
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  have hle : n ≤ N := by
    by_contra! h
    exact hn' (mem_Icc.mpr ⟨h,h2⟩)
  rw [balancedMu_exact h1 hle, sub_self, norm_zero, mul_zero]

theorem muSquareWindow_budget_eq (a : ℝ) (N : ℕ) :
    gridBudget a (balancedMu N) gridDivisor (squareCutoff N) =
      muSquareWindow a N + gridTailBound a (balancedMu N) (squareCutoff N) := by
  rw [gridBudget, muSquareWindow_eq_prefix]

theorem muSquareWindow_lower_of_zero {a : ℝ} (ha : 1/2 < a) {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hr : a ≤ ρ.re) :
    ∀ᶠ N : ℕ in atTop, ‖ρ‖⁻¹ / 2 < muSquareWindow a N := by
  have hn : ρ ≠ 0 := by rintro rfl; rw [zero_re] at hr; linarith
  have hlim := balancedMu_square_tail_tends_to_zero ha
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < ‖ρ‖⁻¹ / 2))] with N hN
  have hh := gridBudget_lower_of_zero gridDivisor_pos (balancedMu_balanced N)
    (by linarith : 0 < a) hz hr (squareCutoff N)
  rw [muSquareWindow_budget_eq] at hh
  linarith

/-- 只需对每个指数各自找到任意远且误差任意小的截断点。 -/
theorem rh_of_muSquareWindow
    (h : ∀ a : ℝ, 1/2 < a → a < 1 → ∀ ε : ℝ, 0 < ε →
      ∀ M : ℕ, ∃ N ≥ M, muSquareWindow a N < ε) : RiemannHypothesis := by
  apply rh_of_gridBudget
  intro a ha ha' ε he
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((balancedMu_square_tail_tends_to_zero ha).eventually
    (gt_mem_nhds (half_pos he)))
  obtain ⟨N,hn,hl⟩ := h a ha ha' (ε/2) (half_pos he) M
  refine ⟨N+1, squareCutoff N, balancedMu N, gridDivisor, gridDivisor_pos,
    balancedMu_balanced N, ?_⟩
  rw [muSquareWindow_budget_eq]
  exact (add_lt_add hl (hM N hn)).trans_eq (add_halves ε)

end FormalDerivativeRiemann.ClassicalZeta
