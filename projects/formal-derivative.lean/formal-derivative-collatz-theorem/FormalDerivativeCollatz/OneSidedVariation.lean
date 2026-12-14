import FormalDerivativeCollatz.DenseIsolatedMiss
import FormalDerivativeCollatz.BoundaryMass

/-! A cell is defective when at least one endpoint misses one.
An isolated odd hit forces a defect to disappear on its right
within two further subdivisions. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable def cellDefect (k : ℕ) : ℝ :=
  orbitBit (fun i => MissesOne i ∨ MissesOne (i+1)) k

noncomputable def cellRecovery (k : ℕ) : ℝ :=
  2 * cellDefect k - cellDefect (2*k) - cellDefect (2*k+1) + 2 * orbitBit IsolatedMiss k

theorem recovery_controls_children (k : ℕ) :
    0 ≤ cellRecovery k ∧
    cellDefect k ≤ cellDefect (2*k) + cellRecovery k ∧
    cellDefect k ≤ cellDefect (2*k+1) + cellRecovery k := by
  classical
  simp only [cellRecovery,cellDefect,orbitBit,IsolatedMiss,MissesOne]
  simp only [show 2*k+1+1 = 2*(k+1) by omega,hitsOne_double]
  by_cases ha : HitsOne k <;> by_cases hb : HitsOne (2*k+1) <;>
    by_cases hc : HitsOne (k+1) <;> norm_num [ha,hb,hc]

theorem recover_right_of_odd_hit {n : ℕ} (ho : Odd n) (hn : HitsOne n) :
    cellDefect n ≤ cellRecovery n + cellRecovery (2*n) := by
  obtain ⟨ha,hb⟩ := odd_hit_adjacent ho hn
  have hz : cellDefect (2*(2*n)) = 0 := by
    rw [show 2*(2*n) = 4*n by omega]
    simp [cellDefect,orbitBit,MissesOne,ha,hb]
  linarith [(recovery_controls_children n).2.1,(recovery_controls_children (2*n)).2.1]

theorem one_sided_cell_bound (k : ℕ) :
    |edgeLeft MissesOne k| + |edgeRight MissesOne k| ≤
      |orbitBit MissesOne (k+1) - orbitBit MissesOne k| +
      2 * orbitBit IsolatedMiss k + 2 * cellRecovery (2*k+1) +
      2 * cellRecovery (2*(2*k+1)) := by
  classical
  have hu : |edgeLeft MissesOne k| + |edgeRight MissesOne k| ≤
      |orbitBit MissesOne (k+1) - orbitBit MissesOne k| +
      2 * orbitBit IsolatedMiss k + 2 * orbitBit (fun i =>
        MissesOne i ∧ HitsOne (2*i+1) ∧ MissesOne (i+1)) k := by
    unfold edgeLeft edgeRight oddBit orbitBit IsolatedMiss MissesOne
    by_cases ha : HitsOne k <;> by_cases hb : HitsOne (2*k+1) <;>
      by_cases hc : HitsOne (k+1) <;> norm_num [ha,hb,hc]
  apply hu.trans
  by_cases h : MissesOne k ∧ HitsOne (2*k+1) ∧ MissesOne (k+1)
  · have hd : cellDefect (2*k+1) = 1 := by
      rw [cellDefect,orbitBit,ite_eq_left]
      exact Or.inr (by rw [show 2*k+1+1 = 2*(k+1) by omega,MissesOne,hitsOne_double]
                       exact h.2.2)
    have hh := recover_right_of_odd_hit (show Odd (2*k+1) from ⟨k,rfl⟩) h.2.1
    rw [hd] at hh
    simp only [orbitBit,ite_eq_left h]
    linarith
  · simp only [orbitBit,ite_eq_right h]
    linarith [(recovery_controls_children (2*k+1)).1,(recovery_controls_children (2*(2*k+1))).1]

noncomputable def defectCount (N : ℕ) : ℝ := ∑ k ∈ range N, cellDefect k

noncomputable def recoveryCount (N : ℕ) : ℝ := ∑ k ∈ range N, cellRecovery k

noncomputable def isolatedCount (N : ℕ) : ℝ := ∑ k ∈ range N, orbitBit IsolatedMiss k

theorem defect_balance (N : ℕ) :
    defectCount (2*N) + recoveryCount N = 2 * defectCount N + 2 * isolatedCount N := by
  rw [defectCount,split_pairs_sum,recoveryCount,defectCount,isolatedCount,
    mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  unfold cellRecovery
  ring

theorem variation_by_recoveries (N : ℕ) :
    bitVariation MissesOne (2*N) ≤ bitVariation MissesOne N + 2 * isolatedCount N +
      2 * recoveryCount (2*N) + 2 * recoveryCount (2*(2*N)) := by
  have hn (k : ℕ) := (recovery_controls_children k).1
  have h₁ : ∑ k ∈ range N, cellRecovery (2*k+1) ≤ recoveryCount (2*N) := by
    rw [recoveryCount,split_pairs_sum]
    exact sum_le_sum fun _ _ => le_add_of_nonneg_left (hn _)
  have h₂ : ∑ k ∈ range N, cellRecovery (2*(2*k+1)) ≤ recoveryCount (2*(2*N)) := by
    rw [recoveryCount,split_pairs_sum,split_pairs_sum]
    apply sum_le_sum
    intro k _
    exact (le_add_of_nonneg_right (hn _)).trans
      (le_add_of_nonneg_left (add_nonneg (hn _) (hn _)))
  rw [missesOne_invariant.variation_exact]
  have h := sum_le_sum (s := range N) fun k _ => one_sided_cell_bound k
  simp only [sum_add_distrib,← mul_sum] at h
  unfold splitMass bitVariation isolatedCount
  rw [sum_add_distrib]
  linarith

noncomputable def defectPotential (N : ℕ) : ℝ :=
  bitVariation MissesOne N + 2 * defectCount (2*N) + 2 * defectCount (2*(2*N))

theorem defectPotential_nonneg (N : ℕ) : 0 ≤ defectPotential N := by
  have hd (n : ℕ) : 0 ≤ defectCount n := by
    apply sum_nonneg
    intro i _
    unfold cellDefect orbitBit
    split <;> norm_num
  have hv : 0 ≤ bitVariation MissesOne N := sum_nonneg fun _ _ => abs_nonneg _
  unfold defectPotential
  linarith [hd (2*N),hd (2*(2*N))]

theorem one_sided_variation_step (N : ℕ) :
    defectPotential (2*N) + bitVariation MissesOne N ≤
      2 * defectPotential N + 2 * isolatedCount N +
      4 * isolatedCount (2*N) + 4 * isolatedCount (2*(2*N)) := by
  unfold defectPotential
  linarith [variation_by_recoveries N,defect_balance (2*N),defect_balance (2*(2*N))]

end FormalDerivativeCollatz
