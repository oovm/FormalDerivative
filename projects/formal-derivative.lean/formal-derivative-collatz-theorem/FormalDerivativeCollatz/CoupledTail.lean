import FormalDerivativeCollatz.CoupledDensity

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
noncomputable section

/-- The cubic loses at most 3d per binary step, including the holding steps.
At d=0 the desired lower bound is already zero. -/
theorem cubic_barrier (H : ℝ) (hH : 0 ≤ H) (k : ℕ) (s : Gap) :
    (3*H^2-3*(k:ℝ)) * s.1 - (s.1:ℝ)^3 ≤ 2*H^3 * survival k s := by
  induction k generalizing s with
  | zero =>
    by_cases hs : s = (0,0)
    · subst s; simp [survival_zero]
    rw [survival,if_neg hs,Nat.cast_zero,mul_one]
    have h := mul_nonneg (sq_nonneg ((s.1:ℝ)-H))
      (show 0 ≤ (s.1:ℝ)+2*H by positivity)
    linarith only [h]
  | succ k ih =>
    obtain ⟨d,e⟩ := s
    cases d with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,zero_pow (by decide : 3 ≠ 0),sub_zero]
      exact mul_nonneg (by positivity) (survival_bounds _ _).1
    | succ d =>
      have hl := ih (left (d+1,e))
      have hr := ih (right (d+1,e))
      rw [survival]
      by_cases he : e%2 = 0
      · simp only [left,right,he,if_true,Nat.cast_succ] at hl hr ⊢
        linarith only [hl,hr,Nat.cast_nonneg d (α := ℝ)]
      · simp only [left,right,he,if_false,Nat.cast_succ] at hl hr ⊢
        linarith only [hl,hr]

theorem adjacent_tail (k : ℕ) (hk : 0 < k) :
    1 ≤ Real.sqrt (3*k) * survival k (0,1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let H := Real.sqrt (3*((j:ℝ)+1))
  have hp : 0 < H := by unfold H; positivity
  have hh : H^2 = 3*((j:ℝ)+1) := Real.sq_sqrt (by positivity)
  have hl := cubic_barrier H hp.le j (left (0,1))
  have hr := cubic_barrier H hp.le j (right (0,1))
  rw [show (left (0,1)).1 = 1 by decide,Nat.cast_one] at hl
  rw [show (right (0,1)).1 = 1 by decide,Nat.cast_one] at hr
  rw [Nat.cast_succ,survival]
  change 1 ≤ H * _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hl,hr,hh]

theorem adjacent_exact (k a : ℕ) :
    misses (Synced k 1) a (2^k) = (2:ℝ)^k * survival k (0,1) := by
  have h := pair_exact k a 1
  rw [Int.natCast_one] at h
  rw [misses_sum,← h]
  refine sum_congr rfl fun t _ => ?_
  have hs : Synced k 1 (a+t) ↔ shortcut^[k] (a+t) = shortcut^[k] (a+t+1) ∧
      oddSteps k (a+t) = oddSteps k (a+t+1) := by
    refine ⟨fun h => h 1 le_rfl,fun hh i hi => ?_⟩
    interval_cases i
    · simp
    · exact hh
  simp only [failure,hs,zero_add,ite_not]

theorem adjacent_lower (k a : ℕ) (hk : 0 < k) :
    (2:ℝ)^k ≤ Real.sqrt (3*k) * misses (Synced k 1) a (2^k) := by
  rw [adjacent_exact,mul_left_comm]
  simpa using mul_le_mul_of_nonneg_left (adjacent_tail k hk) (by positivity : 0 ≤ (2:ℝ)^k)

end

end FormalDerivativeCollatz.Coupling
