import FormalDerivativeSylvester.EulerSquareLengthTarget

/-!
# Two prime powers cannot come from opposite prefixes

The contribution at an old prime grows only by the corresponding
part of the complementary length. Applying this at both primes
bounds the whole row, without assuming either exponent is one.
-/

namespace FormalDerivativeSylvester.EulerSupplier

theorem row_power_bound {q p k n b : ℕ} (hq : 1 < q) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 < k) (hn : 1 < n) (hd : p ∣ rowSum q k) (hb : p^b ∣ rowSum q (k*n)) :
    p^b ≤ n * rowSum q k := by
  have hA := rowSum_gt hq hk
  have hB := rowSum_gt (one_lt_pow₀ hq (by omega : k ≠ 0)) hn
  have h0 : rowSum q k ≠ 0 := by omega
  have h1 : rowSum (q^k) n ≠ 0 := by omega
  have hl : (rowSum (q^k) n).factorization p = n.factorization p :=
    stride_lift hp hp2 hq (by omega) (by omega) hd
  rw [rowSplit hq, hp.pow_dvd_iff_le_factorization (mul_ne_zero h0 h1),
    Nat.factorization_mul h0 h1, Finsupp.add_apply, hl] at hb
  apply Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < n) (by omega))
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero (by omega : n ≠ 0) h0),
    Nat.factorization_mul (by omega : n ≠ 0) h0,Finsupp.add_apply,add_comm]
  exact hb

private theorem small_length {q n : ℕ} (hq : 3 ≤ q) (hn : 3 ≤ n) : n ≤ q^(n-2) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hq
  | succ n hn ih =>
    rw [show n+1-2 = n-2+1 by omega,pow_succ]
    exact le_trans (by omega : n+1 ≤ n*3) (Nat.mul_le_mul ih hq)

theorem double_stride_size {q k n : ℕ} (hq : 3 ≤ q) (hk : 3 ≤ k) (hn : 3 ≤ n) :
    (n * rowSum q k) * (k * rowSum q n) < rowSum q (k*n) := by
  have hx : 1 < q := by omega
  have hsmall : rowSum q n < q^n := by
    have hg := geom_sum_mul_add (q-1) n
    rw [Nat.sub_add_cancel hx.le] at hg
    unfold rowSum
    have := Nat.le_mul_of_pos_right (∑ i ∈ Finset.range n, q^i) (Nat.sub_pos_of_lt hx)
    omega
  have hidx : (k-2)+(n-2)+n ≤ k*(n-1) := by
    have h := Nat.mul_le_mul_left (k-2) (show 2 ≤ n-1 by omega)
    have hk' : k = k-2+2 := by omega
    have he : k*(n-1) = (k-2)*(n-1)+2*(n-1) := by
      rw [← add_mul,← hk']
    omega
  have hlt : (n*k)*rowSum q n < rowSum (q^k) n := by
    calc
      _ < (q^(k-2)*q^(n-2))*q^n := by
        rw [mul_comm n k]
        exact (Nat.mul_lt_mul_of_pos_left hsmall (Nat.mul_pos (by omega : 0 < k)
          (by omega : 0 < n))).trans_le
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul (small_length hq hk) (small_length hq hn)))
      _ ≤ (q^k)^(n-1) := by
        rw [← pow_add,← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right (by omega) hidx
      _ ≤ _ := Finset.single_le_sum (f := fun i => (q^k)^i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  rw [rowSplit hx,show n * rowSum q k * (k * rowSum q n) =
    rowSum q k * (n*k*rowSum q n) by ring]
  exact Nat.mul_lt_mul_of_pos_left hlt (by have := rowSum_gt hx (by omega : 1 < k); omega)

theorem opposite_primes_impossible {q p r k n b c : ℕ} (hq : 3 ≤ q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2)
    (hk : 3 ≤ k) (hn : 3 ≤ n) (he : rowSum q (k*n) = p^b*r^c)
    (hd : p ∣ rowSum q k) (hd' : r ∣ rowSum q n) : False := by
  have ha := row_power_bound (b := b) (n := n) (by omega : 1 < q) hp hp2
    (by omega) (by omega) hd (by rw [he]; exact dvd_mul_right _ _)
  have hb := row_power_bound (b := c) (n := k) (by omega : 1 < q) hr hr2
    (by omega) (by omega) hd' (by rw [mul_comm n k,he]; exact dvd_mul_left _ _)
  exact (double_stride_size hq hk hn).not_ge (by rw [he]; exact Nat.mul_le_mul ha hb)

end FormalDerivativeSylvester.EulerSupplier
