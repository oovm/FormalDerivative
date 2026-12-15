import FormalDerivativeCollatz.CoupledEntranceVisit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The first nonzero ternary digit of a power of a principal unit. -/
theorem turn_digit {P U : ℕ} (hP : 3 ∣ P) (hU : U%3 = 1) (j : ℕ) :
    ∃ v : ℕ, (1+P*U)^j = 1+P*v ∧ v%3 = j%3 := by
  induction j with
  | zero => exact ⟨0,by simp,by rfl⟩
  | succ j ih =>
    obtain ⟨v,hv,hm⟩ := ih
    refine ⟨v+U+P*(v*U),by rw [pow_succ,hv]; ring,?_⟩
    have hd : 3 ∣ P*(v*U) := dvd_mul_of_dvd_left hP _
    omega

theorem ternary_period_exact (a b : ℕ) :
    3^(a+1) ∣ 2^b-1 ↔ 2*3^a ∣ b := by
  have one (k j : ℕ) (hj : 2*3^k ∣ j) : 3^(k+1) ∣ 2^j-1 := by
    obtain ⟨l,rfl⟩ := hj
    obtain ⟨u,hu,he⟩ := ternary_turn k
    obtain ⟨v,hv,_⟩ := turn_digit (dvd_pow_self 3 (by omega : k+1 ≠ 0)) hu l
    rw [pow_mul,he,hv,Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  refine ⟨?_,one a b⟩
  induction a with
  | zero =>
    intro h
    rw [pow_zero,mul_one]
    by_contra hn
    obtain ⟨j,hj⟩ : ∃ j : ℕ, b = 2*j+1 := ⟨b/2,by omega⟩
    have he := one 0 (2*j) (by simp)
    rw [hj,pow_succ] at h
    have hp := Nat.two_pow_pos (2*j)
    norm_num at h he
    omega
  | succ a ih =>
    intro h
    have hb := ih ((pow_dvd_pow 3 (by omega : a+1 ≤ a+1+1)).trans h)
    obtain ⟨j,hj⟩ := hb
    obtain ⟨u,hu,he⟩ := ternary_turn a
    obtain ⟨v,hv,hm⟩ := turn_digit (dvd_pow_self 3 (by omega : a+1 ≠ 0)) hu j
    rw [hj,pow_mul,he,hv,Nat.add_sub_cancel_left,pow_succ 3 (a+1)] at h
    have hd := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (3:ℕ)^(a+1)) h
    have ht : 3 ∣ j := by omega
    rw [hj,pow_succ,← mul_assoc]
    exact Nat.mul_dvd_mul_left _ ht

end FormalDerivativeCollatz.Coupling
