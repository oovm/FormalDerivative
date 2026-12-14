import FormalDerivativeCollatz.GapTransitions

/-! Equal slopes are joined by induction on distance. Non-equal slopes
first reduce the difference of their exponents. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem remove_twos {d : ℕ} {e : ℤ} (hne : e ≠ 0)
    (h : ∀ f : ℤ, f.natAbs ≤ e.natAbs → f%2 = 1 → JoinGap d f) : JoinGap d e := by
  induction hn : e.natAbs using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases ho : e%2 = 1
    · exact h e le_rfl ho
    · apply join_gap_even (f := e/2) (by omega)
      exact ih (e/2).natAbs (by omega) (by omega)
        (fun f hf => h f (by omega)) rfl

theorem join_equal_slopes (e : ℤ) : JoinGap 0 e := by
  induction hn : e.natAbs using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    suffices hp : JoinGap 0 (n : ℤ) by
      rcases show e = n ∨ e = -(n : ℤ) by omega with he|he
      · rwa [he]
      · rw [he]; exact hp.flip
    by_cases hz : n = 0
    · rw [hz]; exact join_gap_same
    by_cases h1 : n = 1
    · rw [h1]; exact join_gap_one
    by_cases ho : (n:ℤ)%2 = 1
    · have hneg : JoinGap 0 (-(n:ℤ)) := by
        let f : ℤ := (1-3*n)/2
        apply join_gap_raise (f := f) (by omega) (by unfold f; omega)
        apply remove_twos (by unfold f; omega)
        intro g hg hgo
        apply join_gap_reduce (d := 0) hgo (f := (g-1)/2) (by rw [pow_zero]; omega)
        exact ih ((g-1)/2).natAbs (by unfold f at hg; omega) _ rfl
      simpa using hneg.flip
    · apply join_gap_even (f := (n:ℤ)/2) (by omega)
      exact ih ((n:ℤ)/2).natAbs (by omega) _ rfl

theorem join_any_gap (d : ℕ) (e : ℤ) : JoinGap d e := by
  induction d generalizing e with
  | zero => exact join_equal_slopes e
  | succ d ih =>
    have hp : ((3:ℤ)^d)%2 = 1 := by
      exact_mod_cast Nat.odd_iff.mp ((by decide : Odd 3).pow (n := d))
    have aux (u : ℤ) (hu : u ≠ 0) : JoinGap (d+1) u := by
      apply remove_twos hu
      intro f _ hf
      exact join_gap_reduce hf (by omega : 2*((f-3^d)/2) = f-(3:ℤ)^d) (ih _)
    by_cases he : e = 0
    · subst e
      have hbig : 1 < (3:ℤ)^(d+1) := one_lt_pow₀ (by decide) (by omega)
      rw [pow_succ] at hbig
      exact join_gap_zero_shift (f := (1-3^d*3)/2) (by rw [pow_succ]; omega) (aux _ (by omega))
    exact aux e he

theorem affine_meeting_powers (x y p q : ℕ) : AffineMeeting x (3^p) y (3^q) := by
  have aux (u v a b : ℕ) (hab : a ≤ b) : AffineMeeting u (3^a) v (3^b) := by
    have h := join_any_gap (b-a) ((v:ℤ)-3^(b-a)*u) u v (3^a)
      ((by decide : Odd 3).pow) (by ring)
    rwa [← pow_add,Nat.sub_add_cancel hab] at h
  rcases le_total p q with he|he
  · exact aux x y p q he
  · exact (aux y x q p he).symm

end FormalDerivativeCollatz
