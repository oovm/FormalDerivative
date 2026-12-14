import FormalDerivativeCollatz.CrossingSeries

/-! Work with all odd periodic points, including all phases of a cycle.
The period in the bound is the least positive return time. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

def CrossesWithinLaps (J n : ℕ) : Prop :=
  Crossed (frTick^[minimalPeriod shortcut n * J] (frStart n))

theorem ratio_loss_laps {n : ℕ} (ho : Odd n) (J : ℕ) :
    let p := minimalPeriod shortcut n
    frRatio (frStart n) ≤ frRatio (frTick^[p*J] (frStart n)) +
      J * ∑ i ∈ range p, (shortcut^[i] n : ℝ)⁻¹ := by
  let p := minimalPeriod shortcut n
  have hr : IsPeriodicPt shortcut p n := isPeriodicPt_minimalPeriod _ _
  induction J with
  | zero => simp
  | succ J ih =>
    have h := frRatio_prefix (fr_valid_iterate (frStart_valid ho) (p*J)) p
    have he : (frTick^[p*J] (frStart n)).1 = n :=
      (frTick_project _ _).trans (hr.mul_const J).eq
    rw [he,← iterate_add_apply,add_comm p (p*J),← Nat.mul_succ] at h
    dsimp only at ih ⊢
    push_cast
    unfold p at h
    linarith

theorem crossed_laps_force_low_visit {n J a : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (hc : CrossesWithinLaps J n)
    (ha : J * (3136 * (31/32 : ℝ)^a) < 1/15) :
    ∃ i < minimalPeriod shortcut n, shortcut^[i] n < 32^a := by
  by_contra! hh
  let p := minimalPeriod shortcut n
  have hm := prefix_reciprocal_tail (n := n) (L := p) iterate_injOn_Iio_minimalPeriod
    (range p) Subset.rfl a (fun i hi => hh i (mem_range.mp hi))
  have hsum := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) J)).trans_lt ha
  have hstart : (2:ℝ)/5 ≤ frRatio (frStart n) := by
    have hodd := Nat.odd_iff.mp ho
    change (2:ℝ)/5 ≤ ((n/2 : ℕ) : ℝ)/n
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast (show 0 < n by omega))]
    exact_mod_cast (show 2*n ≤ n/2*5 by omega)
  have hend := (fr_crossed_iff_ratio (fr_valid_iterate (frStart_valid ho) (p*J))).mp hc
  have h := ratio_loss_laps ho J
  dsimp only at h
  unfold p at hsum hend
  linarith

theorem finite_crossings_within_laps (J : ℕ) :
    {n : ℕ | Odd n ∧ 5 ≤ n ∧ Returns n ∧ CrossesWithinLaps J n}.Finite := by
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < 1/(47040*(J+1:ℝ)))
    (by norm_num : (31:ℝ)/32 < 1)
  rw [lt_div_iff₀ (by positivity)] at ha
  have hb : J * (3136 * (31/32 : ℝ)^a) < 1/15 := by
    have hp : 0 < (31/32 : ℝ)^a := by positivity
    linarith
  apply (periodic_low_visits_finite (32^a)).subset
  rintro n ⟨ho,hn,hr,hc⟩
  obtain ⟨i,_,hi⟩ := crossed_laps_force_low_visit ho hn hc hb
  exact ⟨hr,i,hi.le⟩

end FormalDerivativeCollatz
