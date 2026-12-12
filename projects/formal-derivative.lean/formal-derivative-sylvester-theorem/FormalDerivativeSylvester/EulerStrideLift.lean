import FormalDerivativeSylvester.EulerAllLengths

/-!
# Old primes in a strided geometric block

When p already divides the prefix, only the length contributes to
its valuation in the next block. The value of the block is much larger.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem stride_lift {p q k n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 1 < q) (hk : 0 < k) (hn : 0 < n)
    (hd : p ∣ ∑ i ∈ Finset.range k, q^i) :
    (∑ i ∈ Finset.range n, (q^k)^i).factorization p = n.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hx := one_lt_pow₀ hq hk.ne'
  have hdiv : p ∣ q^k-1 := by
    rw [← geom_sum_mul_of_one_le hq.le]
    exact dvd_mul_of_dvd_left hd _
  have hnx : ¬ p ∣ q^k := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_right hdiv).mp (by rwa [Nat.sub_add_cancel hx.le]))
  have hl := Nat.multiplicity_pow_sub_pow (hp.odd_of_ne_two hp2) hx hdiv hnx hn.ne'
  have hpos : 0 < ∑ i ∈ Finset.range n, (q^k)^i :=
    Finset.sum_pos (fun i _ => pow_pos (by omega : 0 < q^k) i) ⟨0,Finset.mem_range.mpr hn⟩
  rw [one_pow, ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    ← Nat.factorization_def _ hp, ← geom_sum_mul_of_one_le hx.le,
    Nat.factorization_mul hpos.ne' (Nat.sub_pos_of_lt hx).ne', Finsupp.add_apply] at hl
  omega

theorem stride_dominates {q k n : ℕ} (hq : 1 < q) (hk : 3 ≤ k) (hn : 3 ≤ n) :
    n * (∑ i ∈ Finset.range n, q^i) < ∑ i ∈ Finset.range n, (q^k)^i := by
  have hsmall : (∑ i ∈ Finset.range n, q^i) < q^n := by
    have hg := geom_sum_mul_add (q-1) n
    rw [Nat.sub_add_cancel hq.le] at hg
    have := Nat.le_mul_of_pos_right (∑ i ∈ Finset.range n, q^i) (Nat.sub_pos_of_lt hq)
    omega
  have hbig : n < q^n := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hq n)
  have hidx : n+n ≤ k*(n-1) := by
    have := Nat.mul_le_mul_right (n-1) hk
    omega
  calc
    _ < q^n * q^n := Nat.mul_lt_mul_of_lt_of_lt hbig hsmall
    _ ≤ (q^k)^(n-1) := by
      rw [← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) hidx
    _ ≤ _ := Finset.single_le_sum (f := fun i => (q^k)^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))

end FormalDerivativeSylvester.EulerSupplier
