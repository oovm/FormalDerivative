import FormalDerivativeSylvester.EulerDoubleLift

/-!
# Odd lengths supported on at most two odd primes

Both exponents are arbitrary. A prime from one prefix must be the
only prime in the opposite prefix, and then in its own prefix as well.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem power_prefix_equal {p q r k n b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hq : 3 ≤ q) (hk : 3 ≤ k) (hn : 3 ≤ n)
    (hko : Odd k) (hno : Odd n) (he : rowSum q (k*n) = p^b*r^c)
    (hd : p ∣ rowSum q k) : k = n := by
  have hx : 1 < q := by omega
  have he' : rowSum q (n*k) = p^b*r^c := by rwa [mul_comm n k]
  have hnd : ¬ r ∣ rowSum q n := opposite_primes_impossible hq hp hp2 hr hr2 hk hn he hd
  have hdn : rowSum q n ∣ p^b :=
    ((hr.coprime_iff_not_dvd.mpr hnd).symm.pow_right c).dvd_of_dvd_mul_right
      (by rw [← he',rowSplit hx]; exact dvd_mul_right _ _)
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hdn
  have hpos : i ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at hi
    exact (rowSum_gt hx (by omega : 1 < n)).ne' hi
  have hpn : p ∣ rowSum q n := by rw [hi]; exact dvd_pow_self p hpos
  have hkd : ¬ r ∣ rowSum q k := opposite_primes_impossible hq hp hp2 hr hr2 hn hk he' hpn
  have hdk : rowSum q k ∣ p^b :=
    ((hr.coprime_iff_not_dvd.mpr hkd).symm.pow_right c).dvd_of_dvd_mul_right
      (by rw [← he,rowSplit hx]; exact dvd_mul_right _ _)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp hdk
  have hkp := pure_row_length hp hp2 hx (by omega : 1 < k) hko hj
  have hnp := pure_row_length hp hp2 hx (by omega : 1 < n) hno hi
  rcases le_total j i with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hkp hnp).mp
      (row_dvd_length hx (by rw [hj,hi]; exact pow_dvd_pow p h))
  · exact ((Nat.prime_dvd_prime_iff_eq hnp hkp).mp
      (row_dvd_length hx (by rw [hi,hj]; exact pow_dvd_pow p h))).symm

theorem power_row_split_equal {p q r k n b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hq : 3 ≤ q) (hk : 3 ≤ k) (hn : 3 ≤ n)
    (hko : Odd k) (hno : Odd n) (he : rowSum q (k*n) = p^b*r^c) : k = n := by
  have hx : 1 < q := by omega
  obtain ⟨u,hu,hud⟩ := Nat.exists_prime_and_dvd (rowSum_gt hx (by omega : 1 < k)).ne'
  have h : u ∣ p^b*r^c := by
    rw [← he,rowSplit hx]
    exact dvd_mul_of_dvd_left hud _
  rcases hu.dvd_mul.mp h with hu' | hu'
  · have heq := (Nat.prime_dvd_prime_iff_eq hu hp).mp (hu.dvd_of_dvd_pow hu')
    exact power_prefix_equal hp hp2 hr hr2 hq hk hn hko hno he (heq ▸ hud)
  · have heq := (Nat.prime_dvd_prime_iff_eq hu hr).mp (hu.dvd_of_dvd_pow hu')
    exact power_prefix_equal hr hr2 hp hp2 hq hk hn hko hno
      (he.trans (mul_comm _ _)) (heq ▸ hud)

theorem two_power_length_shape {p q N b r c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 3 ≤ q) (hN : 1 < N) (ho : Odd N) (hr : r.Prime) (hr2 : r ≠ 2)
    (he : rowSum q N = p^b*r^c) :
    N.Prime ∨ ∃ t : ℕ, t.Prime ∧ N = t^2 := by
  apply or_iff_not_imp_left.mpr
  intro hc
  let t := N.minFac
  have ht : t.Prime := Nat.minFac_prime hN.ne'
  have hlt : t < N := (Nat.not_prime_iff_minFac_lt hN).mp hc
  have hdiv : t ∣ N := Nat.minFac_dvd N
  have hto := ho.of_dvd_nat hdiv
  obtain ⟨n,hn⟩ := hdiv
  have hno := ho.of_dvd_nat (show n ∣ N by rw [hn]; exact dvd_mul_left _ _)
  have hn3 : 3 ≤ n := by
    by_contra! hn'
    have := Nat.odd_iff.mp hno
    have hx := Nat.mul_le_mul_left t (show n ≤ 1 by omega)
    rw [mul_one] at hx
    omega
  have ht3 : 3 ≤ t := by have := Nat.odd_iff.mp hto; have := ht.one_lt; omega
  have htn := power_row_split_equal (b := b) (c := c) hp hp2 hr hr2 hq ht3 hn3 hto hno (by rwa [← hn])
  exact ⟨t,ht,by rw [sq,hn,← htn]⟩

end FormalDerivativeSylvester.EulerSupplier
