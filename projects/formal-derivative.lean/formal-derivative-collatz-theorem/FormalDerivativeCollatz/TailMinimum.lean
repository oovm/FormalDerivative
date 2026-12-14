import FormalDerivativeCollatz.IntegerCriterion

/-! Find an actual minimum of a tail just beyond a prescribed height.
Include every intermediate ordinary step in the lower bound. -/

namespace FormalDerivativeCollatz

open Function Filter
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a : ℕ → ℕ}

private theorem ordinary_even_lower (b y j : ℕ) (hj : j ≤ b) :
    y ≤ ordinary^[j] (2^b * y) := by
  conv_rhs => rw [← Nat.add_sub_of_le hj, pow_add, mul_assoc, ordinary_even_run]
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem odd_floor_ordinary (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {b : ℕ} (hl : ∀ i, b ≤ x i) (j : ℕ) :
    b ≤ ordinary^[j] (x 0) := by
  induction j using Nat.strong_induction_on generalizing x a with
  | ind j ih =>
    cases j with
    | zero => exact hl 0
    | succ j =>
      rw [iterate_succ_apply,show ordinary (x 0) = 3*x 0+1 by
        simp [ordinary,Nat.odd_iff.mp (ho 0)],← h 0]
      by_cases hj : j ≤ a 0
      · exact (hl _).trans (ordinary_even_lower _ _ _ hj)
      · rw [← Nat.sub_add_cancel (show a 0 ≤ j by omega),iterate_add_apply,ordinary_even_run]
        exact ih (j-a 0) (by omega) (x := fun i => x (i+1)) (a := fun i => a (i+1))
          (fun i => h (i+1)) (fun i => ho (i+1)) (fun i => hl (i+1))

theorem odd_successor_unit (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (i : ℕ) : x (i+1) % 3 ≠ 0 := by
  intro hd
  have hd' := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hd) (2 ^ a i)
  rw [h] at hd'
  omega

theorem odd_tail_minimum (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {m : ℕ} (hm : 0 < m) :
    ∃ i ≥ m, x i ≤ x m ∧ x i % 3 ≠ 0 ∧ ∀ j, x i ≤ ordinary^[j] (x i) := by
  classical
  have he : ∃ y, ∃ i ≥ m, x i = y := ⟨x m,m,le_rfl,rfl⟩
  obtain ⟨i,hi,heq⟩ := Nat.find_spec he
  have hmin (k : ℕ) (hk : m ≤ k) : x i ≤ x k := by
    rw [heq]
    exact Nat.find_min' he ⟨k,hk,rfl⟩
  refine ⟨i,hi,hmin m le_rfl,?_,?_⟩
  · cases i with
    | zero => omega
    | succ i => exact odd_successor_unit h i
  · exact odd_floor_ordinary (x := fun j => x (i+j)) (a := fun j => a (i+j))
      (fun j => by rw [← add_assoc]; exact h _) (fun _ => ho _) (fun j => hmin _ (by omega))

theorem escape_tail_minimum (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {H : ℕ} (hH : x 0 < H) :
    ∃ i, H ≤ x i ∧ 2*x i < 3*H ∧ x i % 3 ≠ 0 ∧ ∀ j, x i ≤ ordinary^[j] (x i) := by
  classical
  have he : ∃ m, ∀ i ≥ m, H ≤ x i :=
    eventually_atTop.1 (hi.nat_tendsto_atTop.eventually_ge_atTop H)
  let m := Nat.find he
  have hfloor : ∀ i ≥ m, H ≤ x i := Nat.find_spec he
  have hm : 0 < m := Nat.pos_of_ne_zero fun e => hH.not_ge (hfloor 0 e.le)
  have hprev : x (m-1) < H := by
    by_contra! hn
    apply Nat.find_min he (show m-1 < m by omega)
    intro i hi'
    rcases lt_or_ge i m with hlt|hge
    · rwa [show i = m-1 by omega]
    · exact hfloor i hge
  have ha := (shortcut_odd_run (ho (m-1)) (h (m-1)) (ho _)).1
  have hb := Nat.mul_le_mul_right (x (m-1+1)) (Nat.le_self_pow ha.ne' 2)
  rw [h,Nat.sub_add_cancel hm] at hb
  obtain ⟨i,hmi,hxi,hu,hlo⟩ := odd_tail_minimum h ho hm
  exact ⟨i,hfloor i hmi,by omega,hu,hlo⟩

end FormalDerivativeCollatz
