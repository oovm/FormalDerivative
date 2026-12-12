import FormalDerivativeSylvester.EulerLengthCube

/-!
# Pell descent at a proper prime power base

Modulo every divisor of the base the transfer matrix is triangular.
At the first odd index divisible by q, its first coordinate has
valuation one at q, including q = 3 when q² divides the base.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem pell_base_readout {s d : ℕ} (hd : d ∣ s+1) (n : ℕ) :
    ((pellPair s n).1 : ZMod d) = (-1)^n*(2*(n : ZMod d)+1) ∧
    ((pellPair s n).2 : ZMod d) = (-1)^n := by
  have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add,Nat.cast_one] at hs
  have he := eq_neg_of_add_eq_zero_left hs
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    rw [pell_step]
    push_cast
    rw [he,ih.1,ih.2,pow_succ]
    constructor <;> ring

theorem pell_base_dvd_iff {s d : ℕ} (hd : d ∣ s+1) (n : ℕ) :
    d ∣ (pellPair s n).1 ↔ d ∣ 2*n+1 := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, (pell_base_readout hd n).1]
  push_cast
  exact (isUnit_one.neg.pow n).mul_right_eq_zero

theorem pell_power_exclusion {s q m n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : 0 < s) (hd : q^2 ∣ s+1) (hm : 0 < m) : (pellPair s n).1 ≠ q^m := by
  intro hx
  have hq1 := hq.one_lt
  have hdiv := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  obtain ⟨h,hh⟩ := hq.odd_of_ne_two hq2
  have hi := (pell_base_dvd_iff hdiv n).mp (by rw [hx]; exact dvd_pow_self _ hm.ne')
  have hp := pell_odd_multiple (h := h) (n := n) s (by rwa [← hh])
  rw [hx] at hp
  obtain ⟨i,_,he⟩ := (Nat.dvd_prime_pow hq).mp hp
  have hlarge := (Nat.le_of_dvd (Nat.succ_pos s) hdiv).trans_lt
    (pell_first_large (h := h) hs (by omega))
  rw [he] at hlarge
  have hi2 : 2 ≤ i := by
    by_contra! hn
    have hle := Nat.pow_le_pow_right hq.pos (show i ≤ 1 by omega)
    rw [pow_one] at hle
    exact hlarge.not_ge hle
  have hbad := (pell_base_dvd_iff hd h).mp (by rw [he]; exact pow_dvd_pow q hi2)
  rw [← hh] at hbad
  exact (show q < q^2 by simpa using pow_lt_pow_right₀ hq1 (by decide : 1 < 2)).not_ge
    (Nat.le_of_dvd hq.pos hbad)

end FormalDerivativeSylvester.EulerSupplier
