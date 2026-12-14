import FormalDerivativeCollatz.ShortPhase
import FormalDerivativeCollatz.ThinSection
import FormalDerivativeCollatz.PowerDensity

/-! Transport a tail minimum to its first dyadic visit without losing the
strict power gap. The endpoint, first-visit witness and future minimum
are all taken on the same orbit. -/

namespace FormalDerivativeCollatz

open Function Real
set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem four_fifths_above_korec : log 3/log 4 < (4:ℝ)/5 := by
  have hh := log_lt_log (by norm_num : (0:ℝ) < 3^5) (by norm_num : (3:ℝ)^5 < 4^4)
  rw [log_pow,log_pow] at hh
  rw [div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 4))]
  norm_num at hh
  linarith

theorem short_visit_power_gap {q n : ℕ} (hq : 150 ≤ q) (hn : n < 2*9^q) :
    (n:ℝ)^((4:ℝ)/5) < ((6^q:ℕ):ℝ) := by
  have hb (k : ℕ) (hk : 17 ≤ k) : 16*6561^k < 7776^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ,pow_succ,← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right ih (by positivity)).trans_le
        (Nat.mul_le_mul_left _ (by decide))
  have he : n^4 < (6^q)^5 := by
    refine (Nat.pow_lt_pow_left hn (by decide : 4 ≠ 0)).trans ?_
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm q 4,mul_comm q 5,pow_mul,pow_mul]
    exact hb q (by omega)
  apply lt_of_not_ge
  intro h
  have hh := pow_le_pow_left₀ (by positivity) h 5
  rw [← Real.rpow_mul_natCast (by positivity),show (4:ℝ)/5*↑(5:ℕ) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast] at hh
  exact he.not_ge (by exact_mod_cast hh)

variable {x a : ℕ → ℕ}

theorem first_visit_power_miss
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {q : ℕ} (hq : RotationDenominator q) (hq' : 150 ≤ q)
    (hu : x 0%3 ≠ 0) (hl : 6^q ≤ x 0) (hb : 2*x 0 < 3*6^q)
    (hf : ∀ j, x 0 ≤ ordinary^[j] (x 0)) :
    ∃ i < q, (∀ j < i, ¬ DyadicSection (x j)) ∧
      ThinSection DyadicSection (x i) ∧ x i < 2*9^q ∧
      (x i:ℝ)^((4:ℝ)/5) < x 0 ∧ (∀ j, x 0 ≤ ordinary^[j] (x i)) ∧
      PowerMiss (4/5) (x i) := by
  have hsq : q^2 ≤ 6^q := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := q)).le 2).trans ?_
    rw [← pow_mul,mul_comm q 2,pow_mul]
    exact Nat.pow_le_pow_left (by decide) q
  have hlow (i : ℕ) : x 0 ≤ x i := by
    obtain ⟨k,hk⟩ := ordinary_reaches_odd h ho i
    rw [← hk]
    exact hf k
  obtain ⟨i,hi,hs,hsize,hfirst⟩ :=
    short_first_dyadic_visit h ho hq hq' hu hb (fun j _ => hsq.trans (hl.trans (hlow j)))
  have hgap : (x i:ℝ)^((4:ℝ)/5) < x 0 :=
    (short_visit_power_gap hq' hsize).trans_le (by exact_mod_cast hl)
  have htail (j : ℕ) : x 0 ≤ ordinary^[j] (x i) := by
    obtain ⟨k,hk⟩ := ordinary_reaches_odd h ho i
    rw [← hk,← iterate_add_apply]
    exact hf _
  have hc : FloorCandidate (x 0) := by
    refine ⟨ho 0,fun k _ => ?_⟩
    rw [← (shortcut_ordinary_counts (x 0) k).1]
    exact hf _
  exact ⟨i,hi,hfirst,⟨x 0,hlow i,hc,x,a,rfl,h,ho,i,rfl,hs,hfirst⟩,hsize,hgap,htail,
    by have := Nat.odd_iff.mp (ho i); omega,fun j => hgap.trans_le (by exact_mod_cast htail j)⟩

theorem escape_forces_thin_power_miss
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (hi : Injective x)
    {q : ℕ} (hq : RotationDenominator q) (hq' : 150 ≤ q) (hx : x 0 < 6^q) :
    ∃ t, 6^q ≤ x t ∧ 2*x t < 3*6^q ∧ (∀ j, x t ≤ ordinary^[j] (x t)) ∧
      ∃ i < q, (∀ k < i, ¬ DyadicSection (x (t+k))) ∧
        ThinSection DyadicSection (x (t+i)) ∧ x (t+i) < 2*9^q ∧
        (x (t+i):ℝ)^((4:ℝ)/5) < x t ∧ (∀ k, x t ≤ ordinary^[k] (x (t+i))) ∧
        PowerMiss (4/5) (x (t+i)) := by
  obtain ⟨t,hl,hb,hu,hf⟩ := escape_tail_minimum h ho hi hx
  refine ⟨t,hl,hb,hf,?_⟩
  exact first_visit_power_miss (x := fun i => x (t+i)) (a := fun i => a (t+i))
    (fun i => by rw [← add_assoc]; exact h _) (fun _ => ho _) hq hq' hu hl hb hf

end FormalDerivativeCollatz
