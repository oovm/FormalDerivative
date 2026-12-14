import FormalDerivativeCollatz.HighJoin

/-! With the true additive errors restored, unequal paths to a common
endpoint constrain the clock difference independently of either length. -/

namespace FormalDerivativeCollatz

open Function Real
set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable def joinError (p : ℕ) : ℝ := 3136 * (31/32 : ℝ)^p / 3

noncomputable def joinPhase (n v d j : ℕ) : ℝ :=
  d * log 2 - ((oddSteps (j+d) n : ℝ) - oddSteps j v) * log 3

private theorem log_path {x m p : ℕ} (hx : 0 < x)
    (hi : Set.InjOn (fun t => shortcut^[t] x) (Set.Iio m))
    (hf : ∀ t < m, 32^p ≤ shortcut^[t] x) :
    (m : ℝ) * log 2 + log (shortcut^[m] x) - (log x + (oddSteps m x : ℝ) * log 3)
      ∈ Set.Icc 0 (joinError p) := by
  obtain ⟨ha,hb⟩ := prefix_residue_bound hx hi p hf
  have hp : 0 < (shortcut^[m] x : ℝ) := by exact_mod_cast shortcut_pos_iterate hx m
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1) ha
  have hu := Real.log_le_log (lt_of_lt_of_le zero_lt_one ha) hb
  rw [Real.log_one] at hl
  rw [Real.log_exp] at hu
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at hl hu
  exact ⟨hl,hu⟩

theorem HighJoin.phase_window {n v d j p : ℕ} (h : HighJoin n v d j)
    (hf : 32^p ≤ v) :
    -joinError p < joinPhase n v d j ∧ joinPhase n v d j ≤ log (3/2) + joinError p := by
  have hv := h.pos
  have hn := hv.trans h.lt
  have hnv := Real.log_lt_log (show (0:ℝ) < v by exact_mod_cast hv)
    (show (v : ℝ) < n by exact_mod_cast h.lt)
  have hl := log_path hn h.simpleLeft (p := p)
    (fun t ht => hf.trans (h.lt.le.trans (h.left t ht.le)))
  have hr := log_path hv h.simpleRight (p := p) (by
    intro t ht
    by_cases he : t = 0
    · simpa [he] using hf
    exact hf.trans (h.lt.le.trans (h.right t (by omega) ht.le)))
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hr
  rw [h.meet,Nat.cast_add] at a ha
  unfold joinPhase
  constructor
  · linarith
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero h.nonempty.ne'
  have hi : Set.InjOn (fun t => shortcut^[t] (shortcut v)) (Set.Iio l) := by
    intro u hu w hw he
    exact Nat.succ.inj (h.simpleRight (x₁ := u+1) (x₂ := w+1)
      (by change u+1 < j; rw [hl]; exact Nat.succ_lt_succ hu)
      (by change w+1 < j; rw [hl]; exact Nat.succ_lt_succ hw)
      (by simp only [iterate_succ_apply]; exact he))
  have hz := (log_path (shortcut_pos hv) hi (p := p) (by
    intro t ht
    rw [← iterate_succ_apply]
    exact hf.trans (h.lt.le.trans (h.right (t+1) (by omega) (by omega))))).1
  have he : oddSteps j v = oddSteps l (shortcut v) + 1 := by
    have aux (t : ℕ) : oddSteps (t+1) v = oddSteps t (shortcut v) + 1 := by
      induction t with
      | zero => simpa only [oddSteps,iterate_zero_apply,zero_add] using h.entrance.1
      | succ t ih =>
        rw [oddSteps_succ,ih,oddSteps_succ t (shortcut v),iterate_succ_apply]
        omega
    rw [hl]
    exact aux l
  have ht := h.right 1 (by decide) h.nonempty
  rw [iterate_one] at ht
  have ht' := Real.log_le_log (show (0:ℝ) < n by exact_mod_cast hn)
    (show (n : ℝ) ≤ shortcut v by exact_mod_cast ht)
  rw [← iterate_succ_apply,← hl] at hz
  rw [he,Nat.cast_add,Nat.cast_one,Real.log_div (by norm_num) (by norm_num)]
  have hj : (j : ℝ) = l + 1 := by exact_mod_cast hl
  rw [hj] at ha
  linarith only [ha,hz,ht']

end FormalDerivativeCollatz
