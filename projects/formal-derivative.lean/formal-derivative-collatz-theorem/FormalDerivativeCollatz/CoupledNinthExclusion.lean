import FormalDerivativeCollatz.CoupledTernaryHeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem LeastMiss.ternary_exclusion {x : ℕ} (hx : LeastMiss x) {a b : ℕ}
    (ha : 2^(a+b) ≤ 3^a) (hb : 0 < b) : ¬3^a ∣ 2^b*x+1 := by
  intro hd
  have h := hx.ternary_height 0 b a hd
  rw [iterate_zero_apply] at h
  have ht := (Nat.mul_le_mul_right (x+1) ha).trans h
  rw [pow_add,mul_assoc,Nat.mul_succ] at ht
  have hp := Nat.le_of_mul_le_mul_left ht (Nat.two_pow_pos a)
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) hb
  rw [pow_zero] at this
  omega

theorem LeastMiss.not_ninth {x : ℕ} (hx : LeastMiss x) (j : ℕ) : 8*x+1 ≠ 9^j := by
  intro he
  have hp := hx.pos
  by_cases h : j < 3
  · interval_cases j
    · omega
    · have : x = 1 := by omega
      exact hx.miss ⟨0,by simpa using this⟩
    · have : x = 10 := by omega
      exact hx.miss ⟨6,by rw [this]; rfl⟩
  apply hx.ternary_exclusion (a := 6) (b := 3) (by decide) (by decide)
  change 3^6 ∣ 8*x+1
  rw [he,show (9:ℕ) = 3^2 by decide,← pow_mul]
  exact pow_dvd_pow _ (by omega)

theorem LeastMiss.index_cost {x : ℕ} (hx : LeastMiss x) (B : ℕ) :
    ∃ m ≥ B, ∀ j : ℕ, 0 < j →
      inputWord (m+1) (shortcut^[2*j-1+3] (ninthLeft j)) = inputWord (m+1) x →
        2^m ≤ j ∧ 2^(2^m) < ninthLeft j := by
  obtain ⟨m,hm,hj⟩ := ninthIndex_expensive hx.not_ninth B
  refine ⟨m,hm,?_⟩
  intro j hp he
  rw [(ninth_orbits hp).2.2.2.1] at he
  have hl := hj j he
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2^m ≤ 2*j-1 by omega)
  have hu : 0 < (2:ℕ)^(2^m) := by positivity
  exact ⟨hl,by unfold ninthLeft; omega⟩

end FormalDerivativeCollatz.Coupling
