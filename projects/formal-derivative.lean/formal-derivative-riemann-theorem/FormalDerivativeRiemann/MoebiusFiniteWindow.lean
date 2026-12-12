import FormalDerivativeRiemann.MoebiusFarTail

/-!
# 离线零点强制反演权重在中间区间留下正误差
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


/-- 精确前缀之后、远尾之前的有限误差。 -/
noncomputable def muWindow (a : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc (N+1) (farCutoff N),
    (((n : ℝ)^(-a) - ((n : ℝ)+1)^(-a))/a) * ‖1 - gridValue (balancedMu N) gridDivisor n‖

theorem muWindow_eq_prefix (a : ℝ) (N : ℕ) :
    muWindow a N = gridPrefix a (balancedMu N) gridDivisor (farCutoff N) := by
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

theorem muWindow_budget_eq (a : ℝ) (N : ℕ) :
    gridBudget a (balancedMu N) gridDivisor (farCutoff N) =
      muWindow a N + gridTailBound a (balancedMu N) (farCutoff N) := by
  rw [gridBudget, muWindow_eq_prefix]

theorem muWindow_lower_of_zero {a : ℝ} (ha : 1/2 < a) {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hr : a ≤ ρ.re) :
    ∀ᶠ N : ℕ in atTop, ‖ρ‖⁻¹ / 2 < muWindow a N := by
  have hn : ρ ≠ 0 := by rintro rfl; rw [zero_re] at hr; linarith
  have hlim := balancedMu_far_tail_tends_to_zero ha
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < ‖ρ‖⁻¹ / 2))] with N hN
  have hh := gridBudget_lower_of_zero gridDivisor_pos (balancedMu_balanced N)
    (by linarith : 0 < a) hz hr (farCutoff N)
  rw [muWindow_budget_eq] at hh
  linarith

/-- 只需对每个指数各自找到任意远且误差任意小的截断点。 -/
theorem rh_of_muWindow
    (h : ∀ a : ℝ, 1/2 < a → a < 1 → ∀ ε : ℝ, 0 < ε →
      ∀ M : ℕ, ∃ N ≥ M, muWindow a N < ε) : RiemannHypothesis := by
  apply rh_of_gridBudget
  intro a ha ha' ε he
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((balancedMu_far_tail_tends_to_zero ha).eventually
    (gt_mem_nhds (half_pos he)))
  obtain ⟨N,hn,hl⟩ := h a ha ha' (ε/2) (half_pos he) M
  refine ⟨N+1, farCutoff N, balancedMu N, gridDivisor, gridDivisor_pos,
    balancedMu_balanced N, ?_⟩
  rw [muWindow_budget_eq]
  exact (add_lt_add hl (hM N hn)).trans_eq (add_halves ε)

end FormalDerivativeRiemann.ClassicalZeta
