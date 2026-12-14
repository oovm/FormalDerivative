import FormalDerivativeCollatz.OrdinaryOrbit

/-! 标准迭代命中 1 当且仅当对应奇数轨道命中 1。反向把除二
过程中的首次命中传给奇部，没有假定命中时刻恰好落在预设的分支端点。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem ordinary_hit_implies_odd_hit {x a : ℕ → ℕ} (k : ℕ)
    (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    (hh : ordinary^[k] (x 0) = 1) : ∃ r, x r = 1 := by
  induction k using Nat.strong_induction_on generalizing x a with
  | ind k ih =>
    cases k with
    | zero => exact ⟨0,hh⟩
    | succ k =>
      rw [iterate_succ_apply,show ordinary (x 0) = 3*x 0+1 by
        simp [ordinary,Nat.odd_iff.mp (ho 0)],← h 0] at hh
      obtain ⟨j,hj,hj'⟩ := ordinary_hit_from_even_run _ _ _ hh
      obtain ⟨r,hr⟩ := ih j (by omega) (x := fun i => x (i+1)) (a := fun i => a (i+1))
        (fun i => h (i+1)) (fun i => ho (i+1)) hj'
      exact ⟨r+1,hr⟩

theorem integerCollatz_iff_odd : IntegerCollatz ↔ OddConvergence := by
  constructor
  · intro hall x a h ho
    have hp : 0 < x 0 := by have := Nat.odd_iff.mp (ho 0); omega
    obtain ⟨k,hk⟩ := hall _ hp
    exact ordinary_hit_implies_odd_hit k h ho hk
  · intro hall n hn
    obtain ⟨b,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    obtain ⟨x,a,hx,h,ho⟩ := odd_orbit_exists hm
    obtain ⟨r,hr⟩ := hall x a h ho
    obtain ⟨k,hk⟩ := ordinary_reaches_odd h ho r
    exact ⟨k+b,by rw [iterate_add_apply,ordinary_even_run,← hx,hk,hr]⟩

end FormalDerivativeCollatz
