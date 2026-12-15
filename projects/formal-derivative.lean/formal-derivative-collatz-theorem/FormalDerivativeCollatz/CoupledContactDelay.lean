import FormalDerivativeCollatz.CoupledContactTriple

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem byTick_ceiling {w D B : ℕ} (hb : 2 ≤ B) (hh : ByTick w D)
    (hw : 2^D*w ≤ B) (j : ℕ) : shortcut^[j] w ≤ B := by
  have hs (x : ℕ) : shortcut x ≤ 2*x := by rw [shortcut]; split <;> omega
  have ha (t : ℕ) : shortcut^[t] w ≤ 2^t*w := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      exact (hs _).trans (Nat.mul_le_mul_left _ ih)
  obtain ⟨k,hk,he⟩ := hh
  by_cases h : j ≤ k
  · exact (ha _).trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (h.trans hk))).trans hw)
  · have hu (t : ℕ) : shortcut^[t] 1 ≤ 2 := by
      induction t with
      | zero => decide
      | succ t ih =>
        rw [iterate_succ_apply',shortcut]
        split <;> omega
    rw [← Nat.sub_add_cancel (by omega : k ≤ j),iterate_add_apply,he]
    exact (hu _).trans hb

theorem left_before_peak {u A w j : ℕ} (hu : u+1 = 2^A*w) (hj : j ≤ A) :
    u ≤ shortcut^[j] u := by
  have he : u+1 = 2^j*(2^(A-j)*w) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hj,hu]
  have ht := (shifted_odd_run j he).1
  have hm := Nat.mul_le_mul_right (2^(A-j)*w) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)
  omega

/-- No restriction on the time observed on the right, even after it reaches one. -/
theorem triple_delayed_meeting {A u w L B : ℕ} (hA : 1 ≤ A)
    (he : u+1 = 2^A*w) (hw : 3 ∣ w) (hb : B < u)
    (hs : ∀ j, shortcut^[j] w ≤ B) (hg : 2^(L-A)*B < 3^A*w-1) :
    ∀ l ≤ L, ∀ m : ℕ, shortcut^[l] u ≠ shortcut^[m] (u+1) := by
  intro l hl m h
  by_cases hm : m ≤ A
  · exact triple_no_early_meeting hA he hw hm h
  have ht : shortcut^[l] u ≤ B := by
    rw [h,he,← Nat.sub_add_cancel (by omega : A ≤ m),iterate_add_apply,shortcut_even_run]
    exact hs _
  by_cases hj : l ≤ A
  · exact hb.not_ge ((left_before_peak he hj).trans ht)
  exact hg.not_ge ((left_early_floor he (le_of_not_ge hj)).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hl A)) ht))

theorem triple_far_from_one {A u w L B : ℕ} (hA : 1 ≤ A)
    (he : u+1 = 2^A*w) (hw : 3 ∣ w) (hb : B < u)
    (hs : ∀ j, shortcut^[j] w ≤ B) (hg : 2^(L-A)*B < 3^A*w-1)
    (hh : HitsOne (u+1)) : ¬ByTick u L ∧ UnmergedEdge L u := by
  have h := triple_delayed_meeting hA he hw hb hs hg
  refine ⟨?_,fun l hl m _ => h l hl m⟩
  intro hu
  obtain ⟨l,hl,he'⟩ := hu
  obtain ⟨j,hj⟩ := hh
  obtain ⟨m,_,hm⟩ := ordinary_implies_byTick hj
  exact h l hl m (he'.trans hm.symm)

end FormalDerivativeCollatz.Coupling
