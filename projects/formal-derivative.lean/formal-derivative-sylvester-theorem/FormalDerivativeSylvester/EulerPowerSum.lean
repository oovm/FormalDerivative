import FormalDerivativeSylvester.EulerPellPrimePower

/-!
# Odd length sums based at a proper power of an odd prime

These are geometric sums evaluated at q^k, not the divisor sums of
q raised to the product of the exponents.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem power_sum_nonsquare {q k n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hk : 2 ≤ k) (hn : 1 < n) (ho : Odd n) :
    ¬ IsSquare (∑ i ∈ Finset.range n, (q^k)^i) := by
  rintro ⟨y,hy⟩
  obtain ⟨m,hm⟩ := ho
  have hqk := one_lt_pow₀ hq.one_lt (by omega : k ≠ 0)
  have hs := Nat.sub_add_cancel hqk.le
  have hy0 : 0 < y := by
    have hp : 0 < ∑ i ∈ Finset.range n, (q^k)^i :=
      Finset.sum_pos (fun i _ => pow_pos (pow_pos hq.pos k) i)
        ⟨0,Finset.mem_range.mpr (by omega)⟩
    rw [hy] at hp
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne')
  have hg := geom_sum_mul_add (q^k-1) n
  rw [hs,hy,hm,pow_succ,pow_mul] at hg
  have he : (q^k-1+1)*((q^k)^m)^2 = (q^k-1)*y^2+1 := by
    rw [hs, ← pow_mul, mul_comm m 2, pow_mul, mul_comm (q^k), sq y, mul_comm (q^k-1)]
    exact hg.symm
  obtain ⟨i,hi⟩ := pell_all (Nat.sub_pos_of_lt hqk) (pow_pos (pow_pos hq.pos k) m) hy0 he
  exact pell_power_exclusion (m := k*m) (n := i) hq hq2 (Nat.sub_pos_of_lt hqk)
    (by rw [hs]; exact pow_dvd_pow q hk) (Nat.mul_pos (by omega) (by omega))
    (by rw [hi,pow_mul])

theorem power_sum_no_plus {p q k n d b : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hk : 2 ≤ k) (hn : 1 < n) (ho : Odd n) (hd : q ∣ p^d+1) :
    (∑ i ∈ Finset.range n, (q^k)^i) ≠ p^b := by
  intro hb
  have hbo : Odd b := by
    rcases Nat.even_or_odd b with ⟨w,hw⟩ | h
    · exact (power_sum_nonsquare hq hq2 hk hn ho ⟨p^w,by rw [hb,hw,pow_add]⟩).elim
    · exact h
  have hx : (p : ZMod q)^b = 1 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [← Nat.cast_pow, ← hb, Finset.sum_range_succ', pow_zero,
      Nat.cast_add,Nat.cast_sum,Nat.cast_one]
    simp [pow_succ, zero_pow (by omega : k ≠ 0)]
  have hy := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at hy
  have hh := congrArg (fun x : ZMod q => x^b) (eq_neg_of_add_eq_zero_left hy)
  rw [← pow_mul, mul_comm d b, pow_mul, hx, one_pow, hbo.neg_one_pow] at hh
  have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp hh)
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)

end FormalDerivativeSylvester.EulerSupplier
