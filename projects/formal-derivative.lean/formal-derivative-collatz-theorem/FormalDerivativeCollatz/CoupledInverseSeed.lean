import FormalDerivativeCollatz.CoupledInverseBand

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
noncomputable section

variable {P : ℕ → Prop}

/-- Remove powers of two twice to obtain a positive-mass seed. -/
theorem invMass_exists (hp : OrbitInvariant P) {n : ℕ} (hn : 0 < n) (hc : P n) :
    ∃ m, 0 < m ∧ 0 < invMass P m := by
  obtain ⟨j,x,hx,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have h := (color_odd hp (Nat.odd_iff.mp hx)).mp ((dyadic_color hp x j).mp hc)
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 3*x+1 ≠ 0)
  rw [he,dyadic_color hp] at h
  have hu : m%3 ≠ 0 := by
    intro hd
    have t := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hd) (2^k))
    rw [← he] at t
    omega
  have := Nat.odd_iff.mp hm
  exact ⟨m,by omega,invMass_seed hm hu h⟩

/-- The ratio to the two-thirds benchmark eventually exceeds every fixed constant. -/
theorem invBand_supercritical (hp : OrbitInvariant P) {n : ℕ} (hn : 0 < n) (hc : P n)
    (C : ℝ) : ∀ᶠ N : ℕ in atTop,
      C * invSize N ≤ ((invSet P (2^18*N) \ invSet P N).card:ℝ) := by
  obtain ⟨m,_,hm⟩ := invMass_exists hp hn hc
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (100000*C / invMass P m)
    (by norm_num : (1:ℝ) < 101/100)
  rw [div_lt_iff₀ hm] at hj
  filter_upwards [eventually_ge_atTop ((2^18)^j*m)] with N hN
  have h := invBand_from_seed hp j hN
  have hle := mul_le_mul_of_nonneg_left hj.le (show 0 ≤ invSize N by unfold invSize; positivity)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 100000)
  rw [← mul_assoc,mul_comm _ (invSize N)]
  exact hle.trans h

end

end FormalDerivativeCollatz.Coupling
