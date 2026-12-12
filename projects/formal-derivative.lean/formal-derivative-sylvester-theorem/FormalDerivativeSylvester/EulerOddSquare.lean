import FormalDerivativeSylvester.EulerPellThree

/-!
# The unique square among prime-power rows with odd base and positive even exponent

The exception at 3^4 has root 11. It cannot be a power of an Euler
prime congruent to one modulo four.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem sigma_three_four : sigma 1 (3^4) = 11^2 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  norm_num [Finset.sum_range_succ]

theorem three_even_square_only {e : ℕ} (he : 0 < e) (hev : Even e)
    (hs : IsSquare (sigma 1 (3^e))) : e = 4 := by
  obtain ⟨y,hy⟩ := hs
  obtain ⟨m,hm⟩ := hev
  have hm0 : 0 < m := by omega
  have hy0 : 0 < y := by
    have hpos := sigma_pos 1 _ (pow_ne_zero e Nat.prime_three.ne_zero)
    rw [hy] at hpos
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
  have hg := geom_sum_mul_add (2 : ℕ) (e+1)
  rw [show 2+1 = (3 : ℕ) by decide, ← sigma_one_apply_prime_pow Nat.prime_three,
    hy, hm, pow_succ, pow_add] at hg
  have heq : (2+1)*(3^m)^2 = 2*y^2+1 := by
    rw [show 2+1 = (3 : ℕ) by decide, sq, sq]
    rw [mul_comm (3^m*3^m) 3, mul_comm (y*y) 2] at hg
    exact hg.symm
  obtain ⟨n,hn⟩ := pell_all (by decide : 0 < 2) (pow_pos Nat.prime_three.pos m) hy0 heq
  have := (pell_three_only (n := n) hm0 (by rw [hn])).2
  omega

theorem odd_row_square_iff {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (he : 0 < e) (hev : Even e) :
    IsSquare (sigma 1 (q^e)) ↔ q = 3 ∧ e = 4 := by
  constructor
  · intro h
    by_cases h3 : q = 3
    · subst q
      exact ⟨rfl, three_even_square_only he hev h⟩
    have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have := hq.one_lt
    exact (prime_even_sum_nonsquare hq (by omega) he hev h).elim
  · rintro ⟨rfl,rfl⟩
    exact ⟨11,by rw [sigma_three_four,sq]⟩

theorem pure_exponent_odd {p q e b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (he : 0 < e) (hev : Even e)
    (hb : sigma 1 (q^e) = p^b) : Odd b := by
  rcases Nat.even_or_odd b with ⟨k,hk⟩ | ho
  · obtain ⟨rfl,rfl⟩ := (odd_row_square_iff hq hq2 he hev).mp
      ⟨p^k,by rw [hb,hk,pow_add]⟩
    rw [sigma_three_four] at hb
    have hb0 : b ≠ 0 := by intro h; norm_num [h] at hb
    have hd : p ∣ 11^2 := by rw [hb]; exact dvd_pow_self _ hb0
    have hh := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp
      (hp.dvd_of_dvd_pow hd)
    omega
  · exact ho

end FormalDerivativeSylvester.EulerSupplier
