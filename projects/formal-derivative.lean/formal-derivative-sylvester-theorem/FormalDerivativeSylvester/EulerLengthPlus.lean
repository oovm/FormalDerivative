import FormalDerivativeSylvester.EulerLengthSeed

/-!
# Distinct witnesses at an odd prime length

If p is one modulo t, no prime of (p^t+1)/(p+1) divides p+1.
Such a prime sees order t at p², whereas a prime of the minus
block sees p^t = 1. The signs separate the two witnesses.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem plus_length_prime {p t : ℕ} (hp : p.Prime) (ht : t.Prime)
    (ht2 : t ≠ 2) (htp : t ∣ p-1) :
    ∃ r : ℕ, r.Prime ∧ t ∣ r-1 ∧ r ∣ p^t+1 ∧ ¬ r ∣ p+1 := by
  have hodd := ht.odd_of_ne_two ht2
  have hd : p+1 ∣ p^t+1 := by
    simpa using hodd.nat_add_dvd_pow_add_pow p 1
  obtain ⟨B,hB⟩ := hd
  have hbig : p < p^t := by simpa using pow_lt_pow_right₀ hp.one_lt ht.one_lt
  obtain ⟨r,hr,hrB⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by
    intro he; rw [he,mul_one] at hB; omega)
  have hrp : r ∣ p^t+1 := by rw [hB]; exact dvd_mul_of_dvd_right hrB _
  have hg : (∑ i ∈ Finset.range t, (p^2)^i) = B * (∑ i ∈ Finset.range t, p^i) := by
    have h1 := geom_sum_mul_add (p-1) t
    have h2 := geom_sum_mul_add (p^2-1) t
    have hp1 := hp.one_lt
    rw [Nat.sub_add_cancel hp1.le] at h1
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), ← pow_mul, mul_comm 2 t,
      pow_mul] at h2
    have he : p^2-1 = (p-1)*(p+1) := by
      have := Nat.sub_add_cancel hp1.le
      have := Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.pos)
      nlinarith [Nat.sub_add_cancel hp1.le]
    apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (one_lt_pow₀ hp1 (by decide : 2 ≠ 0)))
    apply Nat.add_right_cancel (m := 1)
    rw [h2,he]
    calc
      _ = (∑ i ∈ Finset.range t, p^i) * (p-1) * (p^t+1) + 1 := by
        rw [← h1]; ring
      _ = _ := by rw [hB]; ring
  have hrG : r ∣ ∑ i ∈ Finset.range t, (p^2)^i := by
    rw [hg]; exact dvd_mul_of_dvd_left hrB _
  let : Fact r.Prime := ⟨hr⟩
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hrG
  rw [Nat.cast_sum] at hx
  have hy := (ZMod.natCast_eq_zero_iff _ _).mpr hrp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hy
  have hnot : ((p : ZMod r)^2) ≠ 1 := by
    intro h
    have hrt : r ∣ t := (ZMod.natCast_eq_zero_iff _ _).mp (by
      simpa only [Nat.cast_pow, h, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul,mul_one] using hx)
    have he := (Nat.prime_dvd_prime_iff_eq hr ht).mp hrt
    have hp' : (p : ZMod r) = 1 := by
      rw [← he, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at htp
      exact sub_eq_zero.mp htp
    rw [hp',one_pow] at hy
    have h2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]; exact hy)
    exact ht2 (he.symm.trans ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2))
  have hz : ((p : ZMod r)^2)^t = 1 := by
    rw [← pow_mul, mul_comm 2 t, pow_mul, eq_neg_of_add_eq_zero_left hy, neg_sq, one_pow]
  have hn : (p : ZMod r)^2 ≠ 0 := by
    intro h
    rw [h, zero_pow ht.ne_zero] at hz
    exact zero_ne_one hz
  have hord := ((Nat.dvd_prime ht).mp (orderOf_dvd_of_pow_eq_one hz)).resolve_left
    (fun h => hnot (orderOf_eq_one_iff.mp h))
  refine ⟨r,hr,hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn),hrp,?_⟩
  intro h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one] at h
  exact hnot (by rw [eq_neg_of_add_eq_zero_left h, neg_sq, one_pow])

theorem two_length_primes {p t a : ℕ} (hp : p.Prime) (ht : t.Prime) (ht2 : t ≠ 2)
    (htp : t ∣ p-1) (hd : 2*t ∣ a+1) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ t ∣ r-1 ∧ t ∣ s-1 ∧
      r ∣ sigma 1 (p^a) ∧ s ∣ sigma 1 (p^a) := by
  have ht1 := ht.one_lt
  obtain ⟨r,hr,hrt,hlt,hrd⟩ := prime_length_witness (e := t-1) hp ht ht2
    (by rw [Nat.sub_add_cancel ht1.le])
  rw [sigma_one_apply_prime_pow hp,Nat.sub_add_cancel ht1.le] at hrd
  obtain ⟨s,hs,hst,hsd,_⟩ := plus_length_prime hp ht ht2 htp
  have he : (∑ i ∈ Finset.range (2*t), p^i) = (p^t+1) * ∑ i ∈ Finset.range t, p^i := by
    rw [two_mul,Finset.sum_range_add,add_mul,one_mul,Finset.mul_sum]
    simp_rw [pow_add]
    rw [add_comm]
  have h := length_block hp hd
  rw [he] at h
  refine ⟨r,s,hr,hs,?_,hrt,hst,dvd_trans (dvd_mul_of_dvd_right hrd _) h,
    dvd_trans (dvd_mul_of_dvd_left hsd _) h⟩
  rintro rfl
  have hg := geom_sum_mul_add (p-1) t
  rw [Nat.sub_add_cancel hp.one_lt.le] at hg
  rw [← hg, add_assoc, Nat.dvd_add_right (dvd_mul_of_dvd_left hrd _)] at hsd
  have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hsd
  omega

end FormalDerivativeSylvester.EulerSupplier
