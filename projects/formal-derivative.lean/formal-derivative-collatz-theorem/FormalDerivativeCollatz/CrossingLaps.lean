import FormalDerivativeCollatz.RegisterSandwich
import FormalDerivativeCollatz.CrossingCycles

/-! Count complete turns from a periodic odd starting point, without
reinitializing the registers on any later turn. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem oddSteps_concat (n p l : ℕ) :
    oddSteps (p+l) n = oddSteps p n + oddSteps l (shortcut^[p] n) := by
  induction l with
  | zero => simp [oddSteps]
  | succ l ih =>
    rw [← add_assoc,oddSteps_succ,ih,oddSteps_succ,← iterate_add_apply,
      add_comm l p,add_assoc]

theorem oddSteps_laps {n p : ℕ} (hr : IsPeriodicPt shortcut p n) (j : ℕ) :
    oddSteps (p*j) n = oddSteps p n * j := by
  induction j with
  | zero => simp [oddSteps]
  | succ j ih =>
    rw [Nat.mul_succ,oddSteps_concat,(hr.mul_const j).eq,ih,Nat.mul_succ]

theorem fr_crossed_iff_ratio {s : Register} (hs : 2*s.2 < s.1) :
    Crossed s ↔ frRatio s ≤ 1/3 := by
  have hp : 0 < (s.1 : ℝ) := by exact_mod_cast (show 0 < s.1 by omega)
  rw [frRatio,div_le_div_iff₀ hp (by norm_num),one_mul,mul_comm]
  unfold Crossed
  norm_cast

theorem fr_crossed_later {s : Register} (hs : 2*s.2 < s.1) {i j : ℕ} (hij : i ≤ j)
    (hi : Crossed (frTick^[i] s)) : Crossed (frTick^[j] s) := by
  rw [fr_crossed_iff_ratio (fr_valid_iterate hs i)] at hi
  rw [fr_crossed_iff_ratio (fr_valid_iterate hs j)]
  exact (frRatio_antitone hs hij).trans hi

theorem first_crossing_lap {n p : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (hp : 0 < p) (hr : IsPeriodicPt shortcut p n) :
    ∃ j : ℕ, ¬ Crossed (frTick^[p*j] (frStart n)) ∧
      Crossed (frTick^[p*(j+1)] (frStart n)) := by
  classical
  obtain ⟨k,hk⟩ := fr_odd_return_exhausts (frStart_valid ho) ho ⟨p,hp,hr⟩
  have he : ∃ j : ℕ, Crossed (frTick^[p*j] (frStart n)) :=
    ⟨k,fr_crossed_later (frStart_valid ho) (Nat.le_mul_of_pos_left _ hp)
      (by unfold Crossed; rw [hk]; simp)⟩
  have hne : Nat.find he ≠ 0 := by
    intro h
    have ht := Nat.find_spec he
    rw [h,mul_zero,iterate_zero_apply] at ht
    simp only [Crossed,frStart] at ht
    omega
  exact ⟨Nat.find he-1,Nat.find_min he (by omega),by rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)]; exact Nat.find_spec he⟩

theorem crossing_lap_sandwich {n p j : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (hr : IsPeriodicPt shortcut p n)
    (hbefore : ¬ Crossed (frTick^[p*j] (frStart n)))
    (hafter : Crossed (frTick^[p*(j+1)] (frStart n))) :
    2 * (2^p)^j < 3 * (3^(oddSteps p n))^j ∧
    39 * (3^(oddSteps p n))^(j+1) ≤ 38 * (2^p)^(j+1) := by
  have h1 := before_crossing_derivative_lower hbefore
  rw [(hr.mul_const j).eq,oddSteps_laps hr,pow_mul,pow_mul] at h1
  have h2 := crossing_derivative_upper ho hafter
  rw [(hr.mul_const (j+1)).eq,oddSteps_laps hr,pow_mul,pow_mul] at h2
  refine ⟨Nat.lt_of_mul_lt_mul_right h1,?_⟩
  have h3 : 39*(14*n+6) ≤ 38*(15*n+3) := by omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 15*n+3)
  calc
    _ = 39 * ((3^(oddSteps p n))^(j+1) * (15*n+3)) := by ring
    _ ≤ 39 * ((2^p)^(j+1) * (14*n+6)) := Nat.mul_le_mul_left _ h2
    _ = (2^p)^(j+1) * (39*(14*n+6)) := by ring
    _ ≤ (2^p)^(j+1) * (38*(15*n+3)) := Nat.mul_le_mul_left _ h3
    _ = _ := by ring

end FormalDerivativeCollatz
