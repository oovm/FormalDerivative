import FormalDerivativeSylvester.EulerPrefixBound

/-!
# Interchanging the two factors of a row length

If the remainder is prime, the two prefixes either both equal the
remainder or are both powers of the distinguished prime. In the
second case their lengths are prime, and one divides the other.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem row_dvd_length {q k n : ℕ} (hq : 1 < q)
    (hd : rowSum q k ∣ rowSum q n) : k ∣ n := by
  rw [← Nat.pow_sub_one_dvd_pow_sub_one_iff hq, ← geom_sum_mul_of_one_le hq.le,
    ← geom_sum_mul_of_one_le hq.le]
  exact mul_dvd_mul_right hd _

theorem prime_row_split_equal {p q k n b r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 1 < q) (hk : 3 ≤ k) (hn : 3 ≤ n) (hko : Odd k) (hno : Odd n)
    (hr : r.Prime) (he : rowSum q (k*n) = p^b*r) : k = n := by
  have he' : rowSum q (n*k) = p^b*r := by rwa [mul_comm n k]
  have hkg := rowSum_gt hq (by omega : 1 < k)
  have hng := rowSum_gt hq (by omega : 1 < n)
  have heq : ∀ u : ℕ, 1 < u → u ∣ r → u = r :=
    fun u hu hd => ((Nat.dvd_prime hr).mp hd).resolve_left hu.ne'
  have hpow : ∀ u : ℕ, 1 < u → u < r → u ∣ p^b*r → ∃ c : ℕ, u = p^c := by
    intro u hu hlt hd
    have hcop := hr.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd (by omega) h))
    obtain ⟨c,_,hc⟩ := (Nat.dvd_prime_pow hp).mp (hcop.symm.dvd_of_dvd_mul_right hd)
    exact ⟨c,hc⟩
  rcases row_remainder_bound hp hp2 hq hk hn he with ⟨_,hnr⟩ | ⟨_,hkd⟩ <;>
    rcases row_remainder_bound hp hp2 hq hn hk he' with ⟨_,hkr⟩ | ⟨_,hnd⟩
  · obtain ⟨c,hc⟩ := hpow _ hkg hkr (by rw [← he,rowSplit hq]; exact dvd_mul_right _ _)
    obtain ⟨d,hd⟩ := hpow _ hng hnr (by rw [← he',rowSplit hq]; exact dvd_mul_right _ _)
    have hkp := pure_row_length hp hp2 hq (by omega : 1 < k) hko hc
    have hnp := pure_row_length hp hp2 hq (by omega : 1 < n) hno hd
    rcases le_total c d with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hkp hnp).mp
        (row_dvd_length hq (by rw [hc,hd]; exact pow_dvd_pow p h))
    · exact ((Nat.prime_dvd_prime_iff_eq hnp hkp).mp
        (row_dvd_length hq (by rw [hd,hc]; exact pow_dvd_pow p h))).symm
  · exact (hnr.ne (heq _ hng hnd)).elim
  · exact (hkr.ne (heq _ hkg hkd)).elim
  · have h := (heq _ hkg hkd).trans (heq _ hng hnd).symm
    exact Nat.dvd_antisymm (row_dvd_length hq (dvd_of_eq h)) (row_dvd_length hq (dvd_of_eq h.symm))

theorem prime_row_length_shape {p q N b r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 1 < q) (hN : 1 < N) (ho : Odd N) (hr : r.Prime) (he : rowSum q N = p^b*r) :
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
  have htn := prime_row_split_equal (b := b) hp hp2 hq ht3 hn3 hto hno hr (by rwa [← hn])
  exact ⟨t,ht,by rw [sq,hn,← htn]⟩

end FormalDerivativeSylvester.EulerSupplier
