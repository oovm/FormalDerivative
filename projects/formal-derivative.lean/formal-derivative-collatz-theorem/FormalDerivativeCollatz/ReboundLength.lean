import FormalDerivativeCollatz.ReboundRun

/-! Exact finite run lengths, including the odd bit after the last pair. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {x a : ℕ → ℕ}

theorem rebound_run_succ (m n : ℕ) :
    ReboundRun x m (n+1) ↔
      (x (m+1) < x m ∧ x m ≤ x (m+2)) ∧ ReboundRun x (m+2) n := by
  constructor
  · intro hr
    refine ⟨hr 0 (by omega),fun j hj => ?_⟩
    rw [show m+2+2*j = m+2*(j+1) by omega]
    exact hr _ (by omega)
  · rintro ⟨hh,ht⟩ (_|j) hj
    · exact hh
    rw [show m+2*j.succ = m+2+2*j by omega]
    exact ht _ (by omega)

theorem rebound_run_iff (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (m n : ℕ) : ReboundRun x m n ↔ 2*8^n ∣ x m+7 := by
  induction n generalizing m with
  | zero =>
    have := Nat.odd_iff.mp (ho m)
    rw [pow_zero,mul_one]
    exact ⟨fun _ => by omega,fun _ j hj => by omega⟩
  | succ n ih =>
    rw [rebound_run_succ,ih,pow_succ',show 2*(8*8^n) = 8*(2*8^n) by ring]
    by_cases hp : x (m+1) < x m ∧ x m ≤ x (m+2)
    · have he := (rebound_shift h ho hp).2.1
      have hc : Nat.Coprime (8*(2*8^n)) 9 :=
        (show Nat.Coprime 8 9 by decide).mul_left
          ((show Nat.Coprime 2 9 by decide).mul_left ((show Nat.Coprime 8 9 by decide).pow_left n))
      rw [and_iff_right hp]
      constructor
      · intro hd
        apply hc.dvd_of_dvd_mul_left
        rw [← he]
        exact Nat.mul_dvd_mul_left 8 hd
      · intro hd
        have hh := dvd_mul_of_dvd_right hd 9
        rw [← he] at hh
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) hh
    · refine ⟨fun h' => (hp h'.1).elim,fun hd => (hp ((rebound_digit h ho m).mpr ?_)).elim⟩
      exact dvd_trans (show 16 ∣ 8*(2*8^n) by rw [← mul_assoc]; exact dvd_mul_right _ _) hd

theorem rebound_exit (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (m : ℕ) : ∃ n, ReboundRun x m n ∧ ¬ 16 ∣ x (m+2*n)+7 := by
  classical
  have hex : ∃ n, ¬ 16 ∣ x (m+2*n)+7 := by
    by_contra! hd
    let k := x m+7
    have hr : ReboundRun x m k := fun j _ => (rebound_digit h ho _).mpr (hd j)
    have hi := Nat.le_of_dvd (show 0 < x m+7 by omega) ((rebound_run_iff h ho m k).mp hr)
    have hl : k < 8^k := Nat.lt_pow_self (by decide)
    change 2*8^k ≤ k at hi
    omega
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  intro j hj
  exact (rebound_digit h ho _).mpr (not_not.mp (Nat.find_min hex hj))

end FormalDerivativeCollatz
