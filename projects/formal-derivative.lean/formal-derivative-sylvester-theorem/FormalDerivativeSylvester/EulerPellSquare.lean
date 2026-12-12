import FormalDerivativeSylvester.EulerPellMultiple

/-!
# A square geometric sum cannot have prime base at least five

At the first possible index h, X_h is larger than t but not divisible
by t². Thus X_h cannot divide any power of the prime t.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem pell_not_prime_power {s t m n : ℕ} (ht : s+1 = t) (hp : t.Prime)
    (h5 : 5 ≤ t) (hm : 0 < m) : (pellPair s n).1 ≠ t^m := by
  intro hx
  obtain ⟨h,hh⟩ := hp.odd_of_ne_two (by omega)
  have hi := pell_index_dvd (n := n) ht hp h5 (by rw [hx]; exact dvd_pow_self _ hm.ne')
  have hd := pell_odd_multiple (h := h) (n := n) s (by rwa [← hh])
  rw [hx] at hd
  obtain ⟨i,_,hi'⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hlarge := pell_first_large (s := s) (h := h) (by omega) (by omega)
  rw [hi',ht] at hlarge
  have hi2 : 2 ≤ i := by
    by_contra! hn
    have hle := Nat.pow_le_pow_right hp.pos (show i ≤ 1 by omega)
    rw [pow_one] at hle
    exact hlarge.not_ge hle
  apply pell_first_exact ht h5 hh.symm
  rw [hi']
  exact pow_dvd_pow _ hi2

/-- This local theorem uses no Euler equation or restriction on the
prime factors of the geometric sum. -/
theorem prime_even_sum_nonsquare {t e : ℕ} (hp : t.Prime) (h5 : 5 ≤ t)
    (he : 0 < e) (hev : Even e) : ¬ IsSquare (sigma 1 (t^e)) := by
  rintro ⟨y,hy⟩
  obtain ⟨m,hm⟩ := hev
  have hm0 : 0 < m := by omega
  have hy0 : 0 < y := by
    have hpos := sigma_pos 1 _ (pow_ne_zero e hp.ne_zero)
    rw [hy] at hpos
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
  have hg := geom_sum_mul_add (t-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_lt.le, ← sigma_one_apply_prime_pow hp, hy, hm,
    pow_succ, pow_add] at hg
  have ht := Nat.sub_add_cancel hp.one_lt.le
  have heq : (t-1+1)*(t^m)^2 = (t-1)*y^2+1 := by
    rw [ht]
    rw [mul_comm (t^m*t^m) t] at hg
    simpa only [sq,mul_comm (y*y) (t-1)] using hg.symm
  obtain ⟨n,hn⟩ := pell_all (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos m) hy0 heq
  exact pell_not_prime_power (n := n) ht hp h5 hm0 (by rw [hn])

theorem pure_odd_power {t e p b : ℕ} (ht : t.Prime) (h5 : 5 ≤ t)
    (he : 0 < e) (hev : Even e) (hb : sigma 1 (t^e) = p^b) : Odd b := by
  rcases Nat.even_or_odd b with ⟨k,hk⟩ | h
  · exact (prime_even_sum_nonsquare ht h5 he hev ⟨p^k,by rw [hb,hk,pow_add]⟩).elim
  · exact h

end FormalDerivativeSylvester.EulerSupplier
