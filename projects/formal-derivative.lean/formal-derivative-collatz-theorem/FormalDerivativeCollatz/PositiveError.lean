import FormalDerivativeCollatz.TriadicPhases

/-! Clear a positive error one factor of three at a time. The resulting
integer is independent of both the free high bits and the depth. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem clear_one_factor (d : ℕ) {b : ℕ} (hb : 0 < b) :
    ∃ l c : ℕ, 0 < c ∧ ∀ m y n : ℕ, 3^(d+1)*n = 2^(m+l)*y+b →
      3^d*shortcut^[l] n = 2^m*y+c ∧ oddSteps l n = 1 := by
  obtain ⟨a,z,hz,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  have hz' := Nat.odd_iff.mp hz
  have hd := Nat.odd_iff.mp (show Odd (3^d:ℕ) from (by decide : Odd 3).pow)
  have h₁ : 0 < z := by omega
  have h₂ : 0 < 3^d := by positivity
  refine ⟨1+a,(z+3^d)/2,by omega,fun m y n he => ?_⟩
  rw [← add_assoc,add_comm (m+1) a,pow_add 2 a,mul_assoc,← mul_add] at he
  have hcop := ((by decide : Nat.Coprime 2 3).pow_left a).pow_right (d+1)
  have hv : 2^a ∣ n := hcop.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨t,rfl⟩ := hv
  rw [mul_left_comm (3^(d+1))] at he
  have ht := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) he
  rw [pow_succ' 2 m,mul_assoc] at ht
  have ho : t%2 = 1 := by
    have hp : (3^(d+1)*t)%2 = 1 := by omega
    rw [Nat.mul_mod,Nat.odd_iff.mp (show Odd (3^(d+1):ℕ) from (by decide : Odd 3).pow),
      one_mul,Nat.mod_mod] at hp
    exact hp
  have hp : 2*(3^d*shortcut t) = 3^(d+1)*t+3^d := by
    rw [mul_left_comm,twice_shortcut,ho]
    ring
  rw [iterate_add_apply,shortcut_even_run,iterate_one,add_comm 1 a,
    oddSteps_concat,oddSteps_even_run,shortcut_even_run]
  exact ⟨by omega,by simp [oddSteps,ho]⟩

theorem clear_positive_error (d : ℕ) {b : ℕ} (hb : 0 < b) :
    ∃ K w : ℕ, 0 < w ∧ ∀ m y n : ℕ, 3^d*n = 2^(m+K)*y+b →
      shortcut^[K] n = w+2^m*y ∧ oddSteps K n = d := by
  induction d generalizing b with
  | zero =>
    refine ⟨0,b,hb,fun m y n h => ?_⟩
    simpa [oddSteps,add_comm] using h
  | succ d ih =>
    obtain ⟨l,c,hc,hl⟩ := clear_one_factor d hb
    obtain ⟨K,w,hw,hK⟩ := ih hc
    refine ⟨K+l,w,hw,fun m y n h => ?_⟩
    rw [← add_assoc] at h
    obtain ⟨he,ho⟩ := hl (m+K) y n h
    obtain ⟨hf,hg⟩ := hK m y _ he
    rw [iterate_add_apply,hf,add_comm K l,oddSteps_concat,ho,hg,add_comm 1]
    exact ⟨rfl,rfl⟩

theorem positive_error_orbit (d : ℕ) {b : ℕ} (hb : 0 < b) :
    ∃ K w : ℕ, 0 < w ∧ ∀ m y n : ℕ, 3^d*n = 2^(m+K)*y+b →
      shortcut^[m+K] n = shortcut^[m] w+3^oddSteps m w*y ∧
      oddSteps (m+K) n = d+oddSteps m w := by
  obtain ⟨K,w,hw,h⟩ := clear_positive_error d hb
  refine ⟨K,w,hw,fun m y n he => ?_⟩
  obtain ⟨hf,hg⟩ := h m y n he
  rw [iterate_add_apply,hf,(shortcut_lift m w y).2,add_comm m K,oddSteps_concat,
    hg,hf,(shortcut_lift m w y).1]
  exact ⟨rfl,rfl⟩

end FormalDerivativeCollatz
