import FormalDerivativeCollatz.FirstCrossingHeight

/-! Only actual first crossings are bounded in this criterion.
No assumption that every trajectory crosses is used. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

def BoundedFirstCrossings : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Odd n → 5 ≤ n → ∀ d : ℕ, FirstCross (frStart n) d →
    (frStep^[d] (frStart n)).1 ≤ C

theorem periodic_odd_crosses {n : ℕ} (hn : Odd n) (hr : Returns n) :
    ∃ d : ℕ, FirstCross (frStart n) d := by
  classical
  obtain ⟨k,hk⟩ := fr_odd_return_exhausts (frStart_valid hn) hn hr
  have h : ∃ d : ℕ, Crossed (frStep^[d] (frStart n)) := by
    refine ⟨k+oddSteps k (frStart n).1,?_⟩
    rw [frTick_clock,Crossed,hk]
    simp
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hj => Nat.find_min h hj⟩

theorem periodic_visits_crossing_bound {C : ℕ}
    (h : ∀ n : ℕ, Odd n → 5 ≤ n → ∀ d : ℕ, FirstCross (frStart n) d →
      (frStep^[d] (frStart n)).1 ≤ C) {y : ℕ} (hy : 0 < y) (hr : Returns y) :
    ∃ j : ℕ, shortcut^[j] y ≤ max 4 C := by
  obtain ⟨b,n,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
  by_cases hn : 5 ≤ n
  · obtain ⟨p,hp,he⟩ := hr
    have hr' := he.apply_iterate b
    rw [shortcut_even_run] at hr'
    obtain ⟨d,hd⟩ := periodic_odd_crosses ho ⟨p,hp,hr'⟩
    obtain ⟨k,hk⟩ := frStep_crossing_tick d hd.1 hd.2
    have hu := h n ho hn d hd
    rw [hk,frTick_clock,frTick_project] at hu
    exact ⟨k+b,by rw [iterate_add_apply,shortcut_even_run]; exact hu.trans (le_max_right _ _)⟩
  · exact ⟨b,by rw [shortcut_even_run]; omega⟩

theorem periodic_low_visits_finite (B : ℕ) :
    {y : ℕ | Returns y ∧ ∃ j : ℕ, shortcut^[j] y ≤ B}.Finite := by
  classical
  have bound (z : ℕ) : ∃ M : ℕ, Returns z → ∀ k : ℕ, shortcut^[k] z ≤ M := by
    by_cases hz : Returns z
    · obtain ⟨p,hp,he⟩ := hz
      have hi : ¬ Injective (fun k : ℕ => shortcut^[k] z) := fun hi =>
        hp.ne' (hi (a₁ := p) (a₂ := 0) he)
      obtain ⟨M,hM⟩ := shortcut_repeat_bounded hi
      exact ⟨M,fun _ => hM⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose f hf using bound
  apply (Set.finite_Iic ((range (B+1)).sup f)).subset
  rintro y ⟨⟨p,hp,he⟩,j,hj⟩
  have hret : shortcut^[p*j-j] (shortcut^[j] y) = y := by
    rw [← iterate_add_apply,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp)]
    exact he.mul_const j
  have hle := hf (shortcut^[j] y) ⟨p,hp,he.apply_iterate j⟩ (p*j-j)
  rw [hret] at hle
  exact hle.trans (le_sup (f := f) (mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem bounded_first_crossings_iff_finite_periodic :
    BoundedFirstCrossings ↔ {y : ℕ | 0 < y ∧ Returns y}.Finite := by
  constructor
  · rintro ⟨C,hC⟩
    apply (periodic_low_visits_finite (max 4 C)).subset
    exact fun _ hy => ⟨hy.2,periodic_visits_crossing_bound hC hy.1 hy.2⟩
  · intro hfin
    obtain ⟨M,hM⟩ := hfin.bddAbove
    obtain ⟨C,hC⟩ := first_cross_bounded_or_periodic
    refine ⟨max C M,fun n ho hn d hd => ?_⟩
    rcases hC n ho hn d hd with h|h
    · exact h.trans (le_max_left _ _)
    · by_cases hz : (frStep^[d] (frStart n)).1 = 0
      · omega
      exact (hM (show (frStep^[d] (frStart n)).1 ∈ {y : ℕ | 0 < y ∧ Returns y} from
        ⟨Nat.pos_of_ne_zero hz,h⟩)).trans (le_max_right _ _)

end FormalDerivativeCollatz
