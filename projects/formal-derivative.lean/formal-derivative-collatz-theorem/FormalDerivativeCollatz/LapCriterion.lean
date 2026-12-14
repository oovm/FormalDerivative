import FormalDerivativeCollatz.FastPeriodic

/-! Uniformity in the number of laps is equivalent to finiteness of
the full positive periodic set. A single fast phase on each cycle suffices. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false

def BoundedCrossingLaps : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Odd n → 5 ≤ n → Returns n → CrossesWithinLaps J n

def OneFastPhase : Prop :=
  ∃ J : ℕ, ∀ y : ℕ, 0 < y → Returns y → ∃ i : ℕ, let n := shortcut^[i] y
    n < 5 ∨ (Odd n ∧ 5 ≤ n ∧ CrossesWithinLaps J n)

theorem bounded_laps_of_finite_periodic (hf : {n : ℕ | 0 < n ∧ Returns n}.Finite) :
    BoundedCrossingLaps := by
  classical
  have aux (n : ℕ) : ∃ j : ℕ, Odd n → 5 ≤ n → Returns n → CrossesWithinLaps j n := by
    by_cases h : Odd n ∧ 5 ≤ n ∧ Returns n
    · obtain ⟨ho,hn,p,hp,hr⟩ := h
      obtain ⟨j,_,hj⟩ := first_crossing_lap ho hn (hr.minimalPeriod_pos hp)
        (isPeriodicPt_minimalPeriod _ _)
      exact ⟨j+1,fun _ _ _ => hj⟩
    exact ⟨0,fun ho hn hr => (h ⟨ho,hn,hr⟩).elim⟩
  choose j hj using aux
  obtain ⟨J,hJ⟩ := (hf.image j).bddAbove
  refine ⟨J,fun n ho hn hr => ?_⟩
  have hl : j n ≤ J := hJ ⟨n,⟨by omega,hr⟩,rfl⟩
  exact fr_crossed_later (frStart_valid ho) (Nat.mul_le_mul_left _ hl) (hj n ho hn hr)

theorem one_fast_phase_of_bounded_laps (h : BoundedCrossingLaps) : OneFastPhase := by
  obtain ⟨J,hJ⟩ := h
  refine ⟨J,fun y hy hr => ?_⟩
  obtain ⟨b,n,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
  refine ⟨b,?_⟩
  rw [shortcut_even_run]
  by_cases hn : 5 ≤ n
  · obtain ⟨p,hp,hp'⟩ := hr
    have hr' := hp'.apply_iterate b
    rw [shortcut_even_run] at hr'
    exact Or.inr ⟨ho,hn,hJ n ho hn ⟨p,hp,hr'⟩⟩
  exact Or.inl (by omega)

theorem finite_periodic_of_one_fast_phase (h : OneFastPhase) :
    {n : ℕ | 0 < n ∧ Returns n}.Finite := by
  obtain ⟨J,hJ⟩ := h
  obtain ⟨M,hM⟩ := (finite_crossings_within_laps J).bddAbove
  apply (periodic_low_visits_finite (max 4 M)).subset
  rintro y ⟨hy,hr⟩
  obtain ⟨i,hi⟩ := hJ y hy hr
  refine ⟨hr,i,?_⟩
  rcases hi with hl|⟨ho,hn,hc⟩
  · omega
  obtain ⟨p,hp,hr⟩ := hr
  exact (hM (show shortcut^[i] y ∈ {n : ℕ | Odd n ∧ 5 ≤ n ∧ Returns n ∧ CrossesWithinLaps J n}
    from ⟨ho,hn,⟨p,hp,hr.apply_iterate i⟩,hc⟩)).trans (le_max_right _ _)

theorem bounded_laps_iff_finite_periodic :
    BoundedCrossingLaps ↔ {n : ℕ | 0 < n ∧ Returns n}.Finite :=
  ⟨fun h => finite_periodic_of_one_fast_phase (one_fast_phase_of_bounded_laps h),
    bounded_laps_of_finite_periodic⟩

theorem one_fast_phase_iff_bounded_first_crossings :
    OneFastPhase ↔ BoundedFirstCrossings := by
  rw [bounded_first_crossings_iff_finite_periodic]
  exact ⟨finite_periodic_of_one_fast_phase,fun h =>
    one_fast_phase_of_bounded_laps (bounded_laps_of_finite_periodic h)⟩

end FormalDerivativeCollatz
