import FormalDerivativeCollatz.CoupledRunPeriod

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The last odd run places the shifted peak in a fixed ternary class. -/
theorem run_source_mod {a b z : ℕ} (hp : 3^(a+1) ∣ 2^b*z+1) :
    3^(a+1) ∣ z+1 ↔ 2*3^a ∣ b := by
  have he : 2^b*(z+1) = (2^b*z+1)+(2^b-1) := by
    rw [Nat.mul_succ]
    have := Nat.two_pow_pos b
    omega
  have hc : Nat.Coprime (3^(a+1)) (2^b) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  rw [← ternary_period_exact]
  conv_rhs => rw [← Nat.dvd_add_right hp,← he]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,hc.dvd_of_dvd_mul_left⟩

theorem all_odd_source_iff (k z : ℕ) :
    (∃ v : ℕ, 0 < v ∧ oddSteps (k+1) v = k+1 ∧ shortcut^[k+1] v = z) ↔
      3^(k+1) ∣ z+1 := by
  constructor
  · rintro ⟨v,_,ho,he⟩
    have hm := offset_min (k+1) v
    have hh := offset_below_odd v (k+1)
    have hf := fine_affine (k+1) v
    rw [ho] at hm hf
    rw [he] at hf
    have ht : 2^(k+1)*(z+1) = 3^(k+1)*(v+1) := by
      rw [Nat.mul_succ,Nat.mul_succ]
      omega
    apply (((by decide : Nat.Coprime 3 2).pow_left (k+1)).pow_right (k+1)).dvd_of_dvd_mul_left
    exact ⟨v+1,ht⟩
  · rintro ⟨w,hw⟩
    have hp : 0 < w := by by_contra! h; rw [show w = 0 by omega,mul_zero] at hw; omega
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega)
    have := Nat.le_mul_of_pos_right (2^(k+1)) hp
    have he : 2^(k+1)*w-1+1 = 2^(k+1)*w := by omega
    obtain ⟨ha,hb⟩ := shifted_odd_run (k+1) he
    exact ⟨_,by omega,hb,by omega⟩

theorem run_source_iff {m k b u z : ℕ} (hk : k+1 ≤ m) (hd : 2^m ∣ u+1)
    (he : shortcut^[m] u = 2^b*z) :
    (∃ v : ℕ, 0 < v ∧ oddSteps (k+1) v = k+1 ∧ shortcut^[k+1] v = z) ↔
      2*3^k ∣ b := by
  obtain ⟨w,hw⟩ := hd
  have hp := (shifted_odd_run m hw).1
  rw [he] at hp
  exact (all_odd_source_iff k z).trans (run_source_mod ((pow_dvd_pow 3 hk).trans ⟨w,hp⟩))

end FormalDerivativeCollatz.Coupling
