import FormalDerivativeCollatz.CrossingFamily

/-! For any disjoint cycle family and one chosen odd phase per cycle,
the reciprocals of the first crossing lap numbers are summable. -/

namespace FormalDerivativeCollatz

open Filter
set_option autoImplicit false

variable {ι : Type*} {c : ι → PrimitiveCycle} {j : ι → ℕ}

theorem crossing_lap_summable
    (hd : Pairwise (fun i k => Disjoint (c i).support (c k).support))
    (hn : ∀ i, 5 ≤ (c i).x 0) (hj : ∀ i, (c i).CrossingLap (j i)) :
    Summable (fun i => ((j i : ℝ)+1)⁻¹) := by
  have hlog : 0 < Real.log (39/38) := Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
    ((cycle_family_gap_summable hd).div_const (Real.log (39/38)))
  intro i
  rw [le_div_iff₀ hlog,mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  exact ((c i).crossing_gap (hn i) (hj i)).1

theorem finite_fast_crossing_laps
    (hd : Pairwise (fun i k => Disjoint (c i).support (c k).support))
    (hn : ∀ i, 5 ≤ (c i).x 0) (hj : ∀ i, (c i).CrossingLap (j i)) (J : ℕ) :
    {i | j i + 1 ≤ J}.Finite := by
  have ht := (crossing_lap_summable hd hn hj).tendsto_cofinite_zero.eventually_lt_const
    (show (0 : ℝ) < ((J : ℝ)+1)⁻¹ by positivity)
  apply (show {i | ((j i : ℝ)+1)⁻¹ < ((J : ℝ)+1)⁻¹}ᶜ.Finite from ht).subset
  intro i hi hlt
  change j i + 1 ≤ J at hi
  change ((j i : ℝ)+1)⁻¹ < ((J : ℝ)+1)⁻¹ at hlt
  rw [inv_lt_inv₀ (by positivity) (by positivity)] at hlt
  have hle : (j i : ℝ) ≤ J := by exact_mod_cast (show j i ≤ J by omega)
  linarith

end FormalDerivativeCollatz
