import FormalDerivativeCollatz.CrossingLaps
import FormalDerivativeCollatz.CycleFamily

/-! Compare crossing times on different cycles with their joint logarithmic
gap. Only one phase per cycle is allowed in the sum. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem oddSteps_even_run (a y : ℕ) : oddSteps a (2^a*y) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ',mul_assoc,add_comm a 1,oddSteps_concat]
    simp [oddSteps,shortcut,ih]

theorem oddSteps_odd_run {x y a : ℕ} (ho : Odd x) (hy : Odd y) (h : 2^a*y = 3*x+1) :
    oddSteps a x = 1 := by
  have hp := (shortcut_odd_run ho h hy).1
  cases a with
  | zero => omega
  | succ a =>
    rw [pow_succ',mul_assoc] at h
    have he : shortcut x = 2^a*y := by simp [shortcut,Nat.odd_iff.mp ho,← h]
    rw [add_comm a 1,oddSteps_concat,iterate_one,he,oddSteps_even_run]
    simp [oddSteps,Nat.odd_iff.mp ho]

namespace PrimitiveCycle

def ticks (c : PrimitiveCycle) : ℕ := ∑ i ∈ range c.r, c.a i

theorem tick_counts (c : PrimitiveCycle) :
    0 < c.ticks ∧ IsPeriodicPt shortcut c.ticks (c.x 0) ∧ oddSteps c.ticks (c.x 0) = c.r := by
  refine ⟨sum_pos (fun i _ => (shortcut_odd_run (c.odd i) (c.step i) (c.odd _)).1)
    (nonempty_range_iff.mpr c.pos.ne'),(odd_clock_realization c.step c.odd c.r).trans c.back,?_⟩
  suffices aux : ∀ m, oddSteps (∑ i ∈ range m, c.a i) (c.x 0) = m from aux c.r
  intro m
  induction m with
  | zero => simp [oddSteps]
  | succ m ih =>
    rw [sum_range_succ,oddSteps_concat,ih,odd_clock_realization c.step c.odd,
      oddSteps_odd_run (c.odd m) (c.odd _) (c.step m)]

def CrossingLap (c : PrimitiveCycle) (j : ℕ) : Prop :=
  ¬ Crossed (frTick^[c.ticks*j] (frStart (c.x 0))) ∧
    Crossed (frTick^[c.ticks*(j+1)] (frStart (c.x 0)))

theorem crossing_lap_exists (c : PrimitiveCycle) (hn : 5 ≤ c.x 0) :
    ∃ j : ℕ, c.CrossingLap j :=
  first_crossing_lap (c.odd 0) hn c.tick_counts.1 c.tick_counts.2.1

theorem crossing_gap (c : PrimitiveCycle) {j : ℕ} (hn : 5 ≤ c.x 0) (hj : c.CrossingLap j) :
    Real.log (39/38) ≤ ((j : ℝ)+1) * c.gap ∧ j*c.gap < Real.log (3/2) := by
  obtain ⟨_,hr,ho⟩ := c.tick_counts
  obtain ⟨h1,h2⟩ := crossing_lap_sandwich (c.odd 0) hn hr hj.1 hj.2
  rw [ho] at h1 h2
  have u : 2 * ((2:ℝ)^c.ticks)^j < 3 * ((3:ℝ)^c.r)^j := by exact_mod_cast h1
  have v : 39 * ((3:ℝ)^c.r)^(j+1) ≤ 38 * ((2:ℝ)^c.ticks)^(j+1) := by exact_mod_cast h2
  have hu := Real.log_lt_log (by positivity) u
  have hv := Real.log_le_log (by positivity) v
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at hu hv
  change Real.log (39/38) ≤ ((j : ℝ)+1) * (c.ticks * Real.log 2 - c.r * Real.log 3) ∧
    j * (c.ticks * Real.log 2 - c.r * Real.log 3) < Real.log (3/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num)]
  push_cast at hv
  constructor <;> linarith

end PrimitiveCycle

theorem crossing_family_bound {ι : Type*} {c : ι → PrimitiveCycle} {j : ι → ℕ}
    (s : Finset ι) (hd : Set.PairwiseDisjoint (s : Set ι) (fun i => (c i).support))
    (p : ℕ) (hl : ∀ i ∈ s, ∀ n ∈ (c i).support, 32^p ≤ n)
    (hn : ∀ i ∈ s, 5 ≤ (c i).x 0) (hj : ∀ i ∈ s, (c i).CrossingLap (j i)) :
    ∑ i ∈ s, Real.log (39/38) / ((j i : ℝ)+1) ≤ 992 * (31/32 : ℝ)^p := by
  apply le_trans _ (cycle_family_gap_bound (c := c) s hd p hl)
  apply sum_le_sum
  intro i hi
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact ((c i).crossing_gap (hn i hi) (hj i hi)).1

end FormalDerivativeCollatz
