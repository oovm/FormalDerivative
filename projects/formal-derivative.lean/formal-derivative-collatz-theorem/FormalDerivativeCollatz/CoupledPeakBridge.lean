import FormalDerivativeCollatz.UniformBridge
import FormalDerivativeCollatz.CoupledPeakBalance

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A full period suffices, independently of both the residue and the target. -/
theorem ternary_period_cover {n : ℕ} (hn : n%3 ≠ 0) (r : ℕ) :
    ∃ j < 2*3^r, 2^j ≡ n [MOD 3^(r+1)] := by
  obtain ⟨_,h⟩ := bounded_ternary_representatives r
  obtain ⟨a,_,ha⟩ := h n hn
  let p := 2*3^r
  obtain ⟨u,_,hu⟩ := ternary_turn r
  have ht : 2^p ≡ 1 [MOD 3^(r+1)] := by
    unfold p
    rw [Nat.ModEq,hu,Nat.add_mul_mod_self_left]
  refine ⟨a%p,Nat.mod_lt _ (by unfold p; positivity),Nat.ModEq.trans ?_ ha⟩
  have he := (ht.pow (a/p)).mul_left (2^(a%p))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at he
  exact he.symm

theorem timed_bridge {c y H r : ℕ} (hy : y%3 ≠ 0)
    (hs : 2^(2*3^r)+3*c ≤ 2^H) :
    ∃ t j : ℕ, j < 2*3^r ∧ 2^H*y = 2^j+3*(c+3^r*t) ∧
      ordinary^[H+1] (c+3^r*t) = y ∧ ordinaryOdds (H+1) (c+3^r*t) = 1 := by
  have hh : 2*3^r ≤ H := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_right _ _).trans hs)
  have hl := hs.trans (Nat.le_mul_of_pos_right (2^H) (show 0 < y by omega))
  have hu : (2^H*y)%3 ≠ 0 := by
    intro hz
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with h|h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · exact hy (Nat.mod_eq_zero_of_dvd h)
  have hsub : 3*c ≤ 2^H*y := (Nat.le_add_left _ _).trans hl
  obtain ⟨j,hj,he⟩ := ternary_period_cover (n := 2^H*y-3*c) (by omega) r
  have hj' := Nat.pow_le_pow_right (by decide : 0 < 2) hj.le
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : 2^j ≤ 2^H*y-3*c)).mp he
  rw [pow_succ',mul_assoc] at ht
  have h : 2^H*y = 2^j+3*(c+3^r*t) := by rw [mul_add 3 c]; omega
  exact ⟨t,j,hj,h,one_odd_bridge (hj.trans_le hh) h⟩

end FormalDerivativeCollatz.Coupling
