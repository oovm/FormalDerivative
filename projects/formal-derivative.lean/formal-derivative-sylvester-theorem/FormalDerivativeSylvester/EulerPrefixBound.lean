import FormalDerivativeSylvester.EulerStrideLift

/-!
# Comparing both orders of a geometric split

If p occurs in the prefix, the full p-free remainder exceeds the
prefix of the opposite length. Otherwise it contains the entire prefix.
-/

namespace FormalDerivativeSylvester.EulerSupplier

def rowSum (q n : ℕ) : ℕ := ∑ i ∈ Finset.range n, q^i

theorem rowSum_gt {q n : ℕ} (hq : 1 < q) (hn : 1 < n) : 1 < rowSum q n := by
  apply lt_of_lt_of_le (b := q^1)
  · simpa using hq
  · exact Finset.single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hn)

theorem rowSplit {q : ℕ} (hq : 1 < q) (k n : ℕ) :
    rowSum q (k*n) = rowSum q k * rowSum (q^k) n := by
  unfold rowSum
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq)
  rw [mul_comm (∑ i ∈ Finset.range k, q^i),mul_assoc,
    geom_sum_mul_of_one_le hq.le,geom_sum_mul_of_one_le hq.le,
    geom_sum_mul_of_one_le (Nat.one_le_pow k q (by omega)),pow_mul]

theorem row_remainder_bound {p q k n b R : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 1 < q) (hk : 3 ≤ k) (hn : 3 ≤ n) (he : rowSum q (k*n) = p^b*R) :
    (p ∣ rowSum q k ∧ rowSum q n < R) ∨ (¬ p ∣ rowSum q k ∧ rowSum q k ∣ R) := by
  rw [rowSplit hq] at he
  by_cases hd : p ∣ rowSum q k
  · left
    refine ⟨hd,?_⟩
    let B := rowSum (q^k) n
    have hb : B.factorization p = n.factorization p :=
      stride_lift hp hp2 hq (by omega) (by omega) hd
    have hB : B ∣ p^b * R := by rw [← he]; exact dvd_mul_left _ _
    have h0 : R ≠ 0 := by
      have h1 := rowSum_gt hq (by omega : 1 < k)
      have h2 := rowSum_gt (one_lt_pow₀ hq (by omega : k ≠ 0)) (by omega : 1 < n)
      have hz : p^b * R ≠ 0 := by
        rw [← he]
        exact mul_ne_zero (by omega) (by omega)
      exact right_ne_zero_of_mul hz
    have hcop : (B / p^B.factorization p).Coprime p := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have h0B : B ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero (pow_ne_zero b hp.ne_zero) h0) hB
      have hbad : p^(B.factorization p + 1) ∣ B := by
        rw [pow_succ]
        exact dvd_trans (mul_dvd_mul_left _ h) (dvd_of_eq (Nat.ordProj_mul_ordCompl_eq_self B p))
      exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization h0B).mp hbad)
    have hdR := (hcop.pow_right b).dvd_of_dvd_mul_left (dvd_trans (Nat.ordCompl_dvd B p) hB)
    have hle : B ≤ n * R := by
      have hx := Nat.mul_le_mul
        (Nat.le_of_dvd (by omega : 0 < n) (show p^B.factorization p ∣ n by rw [hb]; exact Nat.ordProj_dvd n p))
        (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdR)
      rwa [Nat.ordProj_mul_ordCompl_eq_self] at hx
    exact Nat.lt_of_mul_lt_mul_left ((stride_dominates hq hk hn).trans_le hle)
  · exact Or.inr ⟨hd,((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right b).dvd_of_dvd_mul_left
      (by rw [← he]; exact dvd_mul_right _ _)⟩

theorem pure_row_length {p q N b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 1 < q) (hN : 1 < N) (ho : Odd N) (he : rowSum q N = p^b) : N.Prime := by
  by_contra h
  obtain ⟨k,hk,hk2,hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt hN).mp h
  have hko := Nat.odd_iff.mp (ho.of_dvd_nat hk)
  obtain ⟨n,hn⟩ := hk
  have hno := Nat.odd_iff.mp (ho.of_dvd_nat (show n ∣ N by rw [hn]; exact dvd_mul_left _ _))
  have hn3 : 3 ≤ n := by
    by_contra! hle
    have := Nat.mul_le_mul_left k (show n ≤ 1 by omega)
    rw [mul_one] at this
    omega
  rcases row_remainder_bound (R := 1) (b := b) hp hp2 hq (by omega : 3 ≤ k) hn3
      (by rw [← hn,he,mul_one]) with ⟨_,hgt⟩ | ⟨_,hd⟩
  · exact (rowSum_gt hq (by omega : 1 < n)).not_ge hgt.le
  · exact (rowSum_gt hq hk2).ne' (Nat.eq_one_of_dvd_one hd)

end FormalDerivativeSylvester.EulerSupplier
