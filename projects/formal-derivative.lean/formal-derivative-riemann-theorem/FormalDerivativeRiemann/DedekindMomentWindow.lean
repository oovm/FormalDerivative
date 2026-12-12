import FormalDerivativeRiemann.DedekindMomentTails

/-!
# 有限范数区间及其截断误差
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

/-- 对 c > 4，区间的端点分别为 2^(n/(c+2)) 和 2^(n/(c/2-2))。 -/
noncomputable def momentWindow (c : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊Real.exp (n*Real.log 2/(c/2-2))⌋₊).filter
    (fun j => n*Real.log 2 ≤ (c+2)*Real.log j)

theorem mem_momentWindow {c : ℝ} (hc : 4 < c) (n j : ℕ) :
    j ∈ momentWindow c n ↔ 1 ≤ j ∧ n*Real.log 2 ≤ (c+2)*Real.log j ∧
      (c/2-2)*Real.log j ≤ n*Real.log 2 := by
  simp only [momentWindow, Finset.mem_filter, Finset.mem_Icc]
  by_cases hj : 1 ≤ j
  · have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
    rw [Nat.le_floor_iff (Real.exp_pos _).le, ← Real.log_le_iff_le_exp hj',
      le_div_iff₀ (by linarith : 0 < c/2-2), mul_comm (Real.log j)]
    tauto
  · simp [hj]

noncomputable def windowMoment (c : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ momentWindow c n, momentTerm K c n j

noncomputable def momentMassTwo : ℝ := ∑' j, momentTerm K 2 0 j

theorem windowMoment_le {c : ℝ} (hc : 1 < c) (n : ℕ) :
    windowMoment K c n ≤ ∑' j, momentTerm K c n j :=
  (momentTerm_summable K hc n).sum_le_tsum _ (fun j _ => momentTerm_nonneg K c n j)

theorem windowMoment_error {c : ℝ} (hc : 4 < c) (n : ℕ) :
    (∑' j, momentTerm K c n j) - windowMoment K c n ≤
      (n.factorial:ℝ) / c^n * momentMassTwo K := by
  classical
  let f := (↑(momentWindow c n) : Set ℕ).indicator (momentTerm K c n)
  have hs : Summable f := (momentTerm_summable K (by linarith : 1 < c) n).indicator _
  have he : ∑' j, f j = windowMoment K c n := by
    rw [tsum_eq_sum (s := momentWindow c n) (fun j hj => Set.indicator_of_notMem hj _)]
    exact Finset.sum_congr rfl fun j hj => Set.indicator_of_mem hj _
  have h₂ := momentTerm_summable K (by norm_num : (1:ℝ) < 2) 0
  rw [← he, ← (momentTerm_summable K (by linarith : 1 < c) n).tsum_sub hs, momentMassTwo,
    ← tsum_mul_left]
  refine ((momentTerm_summable K (by linarith : 1 < c) n).sub hs).tsum_le_tsum ?_
    (h₂.mul_left _)
  intro j
  by_cases hj : j ∈ momentWindow c n
  · rw [show f j = momentTerm K c n j from Set.indicator_of_mem hj _, sub_self]
    have hp : 0 < c := by linarith
    exact mul_nonneg (by positivity) (momentTerm_nonneg K 2 0 j)
  rw [show f j = 0 from Set.indicator_of_notMem hj _, sub_zero]
  by_cases hz : j = 0
  · simp [hz,momentTerm]
  apply momentTerm_tail K (by linarith)
  by_contra! ht
  exact hj ((mem_momentWindow hc n j).mpr ⟨Nat.one_le_iff_ne_zero.mpr hz,ht.1.le,ht.2.le⟩)

end FormalDerivativeRiemann.Dedekind
