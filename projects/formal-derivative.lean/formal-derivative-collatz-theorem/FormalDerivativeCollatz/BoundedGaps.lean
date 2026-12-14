import FormalDerivativeCollatz.ConsecutiveMeeting
import FormalDerivativeCollatz.TernaryTarget

/-! A single shared lift sends a whole interval to a given unit target.
Passing through 1 before the meeting would also make the target reach 1. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false

def HitsOne (n : ℕ) : Prop := ∃ j : ℕ, ordinary^[j] n = 1

theorem hitsOne_iff_iterate (n d : ℕ) : HitsOne n ↔ HitsOne (ordinary^[d] n) := by
  constructor
  · rintro ⟨j,hj⟩
    have hcycle : ordinary^[3*d] 1 = 1 := by
      rw [iterate_mul]
      exact iterate_fixed (show ordinary^[3] 1 = 1 by decide) d
    refine ⟨j+2*d,?_⟩
    rw [← iterate_add_apply,show j+2*d+d = 3*d+j by omega,iterate_add_apply,hj,hcycle]
  · rintro ⟨j,hj⟩
    exact ⟨j+d,by rw [iterate_add_apply,hj]⟩

theorem consecutive_to_target {y : ℕ} (hy : y%3 ≠ 0) (m B : ℕ) :
    ∃ b d : ℕ, B < b ∧ ∀ i ≤ m, ordinary^[d] (b+i) = y := by
  obtain ⟨k,b,r,c,hb,hc,h⟩ := consecutive_unit_meeting m
  obtain ⟨j,t,ht,he⟩ := hit_ternary_target hy hc r B
  have hbt : t ≤ 2^k*t := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨b+2^k*t,j+(k+r),by omega,?_⟩
  intro i hi
  rw [add_right_comm b,iterate_add_apply,(h i hi t).2.2,← he,ordinary_even_run]

theorem orbit_unit_target {n : ℕ} (hn : 0 < n) :
    ∃ d : ℕ, ordinary^[d] n % 3 ≠ 0 := by
  obtain ⟨k,x,hx,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  refine ⟨k+1,?_⟩
  rw [iterate_succ_apply',ordinary_even_run]
  simp [ordinary,Nat.odd_iff.mp hx]

theorem counterexample_intervals (h : ¬ IntegerCollatz) (m B : ℕ) :
    ∃ b : ℕ, B < b ∧ ∀ i ≤ m, ¬ HitsOne (b+i) := by
  change ¬ ∀ n : ℕ, 0 < n → HitsOne n at h
  push Not at h
  obtain ⟨n,hn,hn'⟩ := h
  obtain ⟨k,hk⟩ := orbit_unit_target hn
  obtain ⟨b,d,hb,hd⟩ := consecutive_to_target hk m B
  refine ⟨b,hb,fun i hi hbad => hn' ((hitsOne_iff_iterate n k).mpr ?_)⟩
  rw [← hd i hi]
  exact (hitsOne_iff_iterate _ _).mp hbad

/-- A uniform bound on gaps is needed only beyond an arbitrary threshold. -/
theorem integerCollatz_iff_bounded_gaps :
    IntegerCollatz ↔ ∃ m B : ℕ, ∀ b > B, ∃ i ≤ m, HitsOne (b+i) := by
  constructor
  · exact fun h => ⟨0,0,fun b hb => ⟨0,le_rfl,h b hb⟩⟩
  · rintro ⟨m,B,h⟩
    by_contra hn
    obtain ⟨b,hb,hbad⟩ := counterexample_intervals hn m B
    obtain ⟨i,hi,hh⟩ := h b hb
    exact hbad i hi hh

end FormalDerivativeCollatz
