import FormalDerivativeSylvester.EulerHalfReturn
import FormalDerivativeSylvester.EulerCyclotomic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Excluding the exceptional return for the actual Euler sum

The positive congruence alone admits the exceptional norm. The divisor sum
also divides out p - 1, which rules out that norm for an odd half-length.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

private theorem cube_step {q x : ℕ} (hq : q.Prime) (h3 : q % 3 ≠ 1)
    (hx : 1 < x) (hn : ¬ q ∣ x-1) : ¬ q ∣ x^3-1 := by
  intro hd
  let : Fact q.Prime := ⟨hq⟩
  have he : (x : ZMod q)^3 = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have hxq := ZMod.pow_card (x : ZMod q)
  have hx1 : (x : ZMod q) = 1 := by
    rcases (show q = 3*(q/3) ∨ q = 3*(q/3)+2 by omega) with h | h
    · exact hxq.symm.trans ((congrArg (fun n : ℕ => (x : ZMod q)^n) h).trans
        (by rw [pow_mul, he, one_pow]))
    · have hs : (x : ZMod q) = (x : ZMod q)^2 := by
        calc
          _ = (x : ZMod q)^q := hxq.symm
          _ = (x : ZMod q)^(3*(q/3)+2) := congrArg (fun n : ℕ => (x : ZMod q)^n) h
          _ = _ := by rw [pow_add, pow_mul, he, one_pow, one_mul]
      calc
        _ = (x : ZMod q)^2 := hs
        _ = (x : ZMod q)^3 := by
          rw [pow_succ _ 2]
          exact (sq _).trans (congrArg (fun z => z * (x : ZMod q)) hs)
        _ = 1 := he
  apply hn
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx.le, Nat.cast_one, hx1, sub_self]

private theorem norm_descent {q s : ℕ} (hq : q.Prime) (h3 : q % 3 ≠ 1)
    {j p : ℕ} (hj : Odd j) (hp : 5 ≤ p) (hn : ¬ q ∣ p-1)
    (hc : Nat.Coprime (p^j) 3) (he : p^j = q^s*q^s+q^s+1) : False := by
  induction j using Nat.strong_induction_on generalizing p with
  | ind j ih =>
    have ho := Nat.odd_iff.mp hj
    by_cases h : j % 3 = 0
    · have hj' : Odd (j/3) := Nat.odd_iff.mpr (by omega)
      have hpow : (p^3)^(j/3) = p^j := by rw [← pow_mul, show 3*(j/3)=j by omega]
      have hp' := Nat.le_self_pow (by decide : 3 ≠ 0) p
      exact ih (j/3) (by omega) hj' (p := p^3) (by omega)
        (cube_step hq h3 (by omega) hn) (by rwa [hpow]) (by rwa [hpow])
    · have hle := eisenstein_obstruction hc he (by omega)
        ((hq.coprime_iff_not_dvd.mpr hn).pow_left s) (by omega)
      omega

/-- A prime-power input to the exceptional norm must share its prime
with p - 1, even when the odd exponent j is divisible by three. -/
theorem exceptional_base {q s p j : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : q.Prime) (hj : Odd j) (he : p^j = q^s*q^s+q^s+1) : q ∣ p-1 := by
  have hc : Nat.Coprime (p^j) 3 :=
    ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_left j
  have h3 : q % 3 ≠ 1 := by
    intro hq1
    have hq' : q ≡ 1 [MOD 3] := hq1
    have hm : q^s ≡ 1 [MOD 3] := by simpa using hq'.pow s
    have hd : 3 ∣ p^j := by
      rw [he]
      exact Nat.modEq_zero_iff_dvd.mp (((hm.mul hm).add hm).add_right 1)
    exact Nat.prime_three.coprime_iff_not_dvd.mp hc.symm hd
  by_contra hn
  exact norm_descent hq h3 hj h5 hn hc he

/-- Cancelling the same m in both expressions for p^(2j)-1 leaves
(m+1)(p^j+1); no odd prime of m can divide this product. -/
theorem exceptional_no_sum {q s p j a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hj : Odd j) (ha : a+1 = 2*j)
    (hs : 0 < s) (he : p^j = q^s*q^s+q^s+1) : ¬ q^s ∣ sigma 1 (p^a) := by
  rintro ⟨k,hk⟩
  have h := geom_sum_mul_add (p-1) (a+1)
  rw [Nat.sub_add_cancel hp.one_lt.le, ← sigma_one_apply_prime_pow hp, hk, ha,
    two_mul, pow_add] at h
  have hid : k*(p-1) = (q^s+1)*(p^j+1) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos s)
    linear_combination h + (p^j+1) * he
  have hd := dvd_mul_of_dvd_right (exceptional_base hp h5 hq hj he) k
  rw [hid] at hd
  have hq' := dvd_pow_self q hs.ne'
  rcases hq.dvd_mul.mp hd with h1 | h2
  · exact hq.not_dvd_one ((Nat.dvd_add_right hq').mp h1)
  · rw [he, add_assoc, Nat.dvd_add_right (dvd_add (dvd_mul_of_dvd_left hq' _) hq')] at h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)

/-- The actual return always costs at least three times its multiplicity
when a single supplying prime power supplies the Euler half-length. -/
theorem half_return_bound {p q j a e s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hj : Odd j) (hq : q.Prime) (hq2 : q ≠ 2) (ha : a+1 = 2*j)
    (hd : p^j ∣ sigma 1 (q^e)) (hr : q^s ∣ sigma 1 (p^a)) : 3*s ≤ e := by
  rcases half_return hp h5 (by omega) hq hq2 ha hd hr with h | ⟨h,he,_⟩
  · exact h
  · exact (exceptional_no_sum hp h5 hq hq2 hj ha (by omega) he hr).elim

end FormalDerivativeSylvester.EulerSupplier
