import FormalDerivativeCollatz.RegisterTail

/-! At every odd return the integer Q strictly decreases unless it is zero.
A universal crossing assertion thus tests escape alone. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem frRatio_antitone {s : Register} (hv : 2*s.2 < s.1) :
    Antitone (fun k : ℕ => frRatio (frTick^[k] s)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [iterate_succ_apply']
  exact (frRatio_tick (fr_valid_iterate hv k)).1

theorem fr_odd_return_exhausts {s : Register} (hv : 2*s.2 < s.1)
    (ho : Odd s.1) (hr : Returns s.1) :
    ∃ k : ℕ, (frTick^[k] s).2 = 0 := by
  obtain ⟨p,hp,hp'⟩ := hr
  change shortcut^[p] s.1 = s.1 at hp'
  suffices aux : ∀ a : ℕ, ∀ z : Register, z.1 = s.1 → 2*z.2 < z.1 → z.2 ≤ a →
      ∃ k : ℕ, (frTick^[k] z).2 = 0 from aux s.2 s rfl hv le_rfl
  intro a
  induction a with
  | zero =>
    intro z _ _ hz
    exact ⟨0,by simpa using hz⟩
  | succ a ih =>
    intro z he hz ha
    by_cases hq : z.2 = 0
    · exact ⟨0,hq⟩
    have hfirst := (frRatio_tick hz).2.2 (he.symm ▸ ho) (by omega)
    have hstep : frRatio (frTick^[p] z) < frRatio z :=
      (frRatio_antitone hz (show 1 ≤ p from hp)).trans_lt hfirst
    have hret : (frTick^[p] z).1 = s.1 := by rw [frTick_project,he,hp']
    unfold frRatio at hstep
    rw [hret,he] at hstep
    have hdrop : (frTick^[p] z).2 < z.2 := by
      have hpos : 0 < (s.1 : ℝ) := by exact_mod_cast (show 0 < s.1 by omega)
      exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp hstep
    obtain ⟨k,hk⟩ := ih _ hret (fr_valid_iterate hz p) (by omega)
    exact ⟨k+p,by rw [iterate_add_apply,hk]⟩

theorem register_exhausts_of_no_escape (hne : NoSummableEscape) {n : ℕ} (hn : Odd n) :
    ∃ k : ℕ, (frTick^[k] (frStart n)).2 = 0 := by
  obtain ⟨x,a,hx,h,ho⟩ := odd_orbit_exists hn
  have hi : ¬ Injective x := fun hi => hne x a h ho (inverse_slope_summable h ho hi)
  obtain ⟨c,i,hc,_⟩ := primitive_cycle_of_repeat h ho hi
  let t := ∑ j ∈ range i, a j
  have he : (frTick^[t] (frStart n)).1 = c.x 0 := by
    rw [frTick_project,show (frStart n).1 = x 0 from hx.symm,hc]
    exact odd_clock_realization h ho i
  have hr : Returns (c.x 0) := by
    refine ⟨∑ j ∈ range c.r, c.a j,?_,(odd_clock_realization c.step c.odd c.r).trans c.back⟩
    exact sum_pos (fun j _ => (shortcut_odd_run (c.odd j) (c.step j) (c.odd _)).1)
      (nonempty_range_iff.mpr c.pos.ne')
  obtain ⟨k,hk⟩ := fr_odd_return_exhausts (fr_valid_iterate (frStart_valid hn) t)
    (by rw [he]; exact c.odd 0) (by rw [he]; exact hr)
  exact ⟨k+t,by rw [iterate_add_apply,hk]⟩

def RegisterCrossing : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n → ∃ d : ℕ, Crossed (frStep^[d] (frStart n))

def RegisterExhaustion : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n → ∃ d : ℕ, (frStep^[d] (frStart n)).2 = 0

theorem register_exhaustion_of_no_escape (hne : NoSummableEscape) : RegisterExhaustion := by
  intro n hn _
  obtain ⟨k,hk⟩ := register_exhausts_of_no_escape hne hn
  exact ⟨k+oddSteps k (frStart n).1,by rw [frTick_clock,hk]⟩

theorem register_crossing_of_exhaustion (he : RegisterExhaustion) : RegisterCrossing := by
  intro n hn hl
  obtain ⟨d,hd⟩ := he n hn hl
  exact ⟨d,by unfold Crossed; rw [hd]; simp⟩

theorem no_escape_of_register_crossing (hc : RegisterCrossing) : NoSummableEscape := by
  classical
  intro x a h ho hs
  obtain ⟨i,hl,hn⟩ := escape_without_register_crossing h ho
    ((injective_iff_inverse_slope_summable h ho).mpr hs)
  have he := hc _ (ho i) hl
  have hf := Nat.find_spec he
  obtain ⟨k,hk⟩ := frStep_crossing_tick _ hf (fun _ hlt => Nat.find_min he hlt)
  rw [hk,frTick_clock] at hf
  exact hn k hf

theorem no_escape_iff_register_crossing : NoSummableEscape ↔ RegisterCrossing :=
  ⟨fun h => register_crossing_of_exhaustion (register_exhaustion_of_no_escape h),
    no_escape_of_register_crossing⟩

theorem no_escape_iff_register_exhaustion : NoSummableEscape ↔ RegisterExhaustion :=
  ⟨register_exhaustion_of_no_escape,fun h => no_escape_of_register_crossing
    (register_crossing_of_exhaustion h)⟩

theorem integerCollatz_iff_register_crossing_and_cycles :
    IntegerCollatz ↔ RegisterCrossing ∧ OnlyUnitCycle := by
  rw [integerCollatz_iff_escape_and_cycles,no_escape_iff_register_crossing]

end FormalDerivativeCollatz
