import FormalDerivativeSylvester.EulerResidualPermutation

/-!
# A residual equal to three detects a missing prime

Divisibility by three forces a full block of length three. A prime
congruent to two modulo three cannot divide the block.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- A factor of the length gives a block of the geometric sum. -/
theorem length_block {q e d : ℕ} (hq : q.Prime) (hd : d ∣ e+1) :
    (∑ i ∈ Finset.range d, q^i) ∣ sigma 1 (q^e) := by
  obtain ⟨k,hk⟩ := hd
  rw [sigma_one_apply_prime_pow hq, hk]
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hq.one_lt)
  rw [geom_sum_mul_of_one_le hq.one_lt.le, geom_sum_mul_of_one_le hq.one_lt.le, pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (q^d) 1 k

theorem three_length {q e : ℕ} (hq : q.Prime) (he : Even e)
    (hd : 3 ∣ sigma 1 (q^e)) : q % 3 = 1 ∧ 3 ∣ e+1 := by
  have hg := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_lt.le, ← sigma_one_apply_prime_pow hq] at hg
  have hpow : (q : ZMod 3)^(e+1) = 1 := by
    rw [← Nat.cast_pow, ← hg, Nat.cast_add, Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul, zero_add, Nat.cast_one]
  have h1 : (q : ZMod 3) = 1 := by
    have hne : (q : ZMod 3) ≠ 0 := by
      intro hz
      rw [hz,zero_pow (Nat.succ_ne_zero _)] at hpow
      exact zero_ne_one hpow
    have h2 : (q : ZMod 3)^2 = 1 := ZMod.pow_card_sub_one_eq_one hne
    obtain ⟨k,hk⟩ := he
    rw [hk, ← two_mul, pow_succ, pow_mul, h2, one_pow, one_mul] at hpow
    exact hpow
  constructor
  · have h := congrArg ZMod.val h1
    rw [ZMod.val_natCast] at h
    exact h.trans (by decide)
  · rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
    rw [sigma_one_apply_prime_pow hq, Nat.cast_sum] at hd
    simpa [h1] using hd

/-- This is a local assertion: no perfection hypothesis. -/
theorem third_coprime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (q : ℕ) :
    (q^2+q+1).Coprime p := by
  let : Fact p.Prime := ⟨hp⟩
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz
  have hc : (q : ZMod p)^3 = 1 := by
    linear_combination ((q : ZMod p) - 1) * hz
  have hne : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 3 ≠ 0)] at hc
    exact zero_ne_one hc
  have h1 := ZMod.pow_card_sub_one_eq_one hne
  rw [show p-1 = 3*(p/3)+1 by omega, pow_succ, pow_mul, hc, one_pow, one_mul] at h1
  rw [h1] at hz
  have hp0 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by norm_num at hz ⊢; exact hz)
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp0
  omega

theorem no_third_residual {p q e b : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hq : q.Prime) (he : Even e) : sigma 1 (q^e) ≠ p^b * 3 := by
  intro hx
  have hd : 3 ∣ sigma 1 (q^e) := by rw [hx]; exact dvd_mul_left _ _
  have h := length_block hq (three_length hq he hd).2
  rw [hx, show (∑ i ∈ Finset.range 3, q^i) = q^2+q+1 by
    simp [Finset.sum_range_succ]; ring] at h
  have hle := Nat.le_of_dvd (by decide : 0 < 3)
    (((third_coprime hp hp3 q).pow_right b).dvd_of_dvd_mul_left h)
  have := hq.one_lt
  nlinarith

end FormalDerivativeSylvester.EulerSupplier
