import FormalDerivativeSylvester.EulerPowerSum

/-!
# Composite lengths in the plus group

Both factors in the geometric decomposition retain a nontrivial part
after the full Euler powers have been removed. The two remaining parts
are not assumed to be coprime.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem split_length_product {q k n e : ℕ} (hq : q.Prime) (hk : 1 < k)
    (he : e+1 = k*n) :
    sigma 1 (q^e) = sigma 1 (q^(k-1)) * (∑ i ∈ Finset.range n, (q^k)^i) := by
  rw [sigma_one_apply_prime_pow hq,sigma_one_apply_prime_pow hq,
    Nat.sub_add_cancel hk.le,he]
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq.one_lt)
  rw [mul_comm (∑ i ∈ Finset.range k, q^i),mul_assoc,
    geom_sum_mul_of_one_le hq.one_lt.le,geom_sum_mul_of_one_le hq.one_lt.le,
    geom_sum_mul_of_one_le (Nat.one_le_pow k q hq.pos),pow_mul]

theorem plus_split_residual {p q k n e d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p^d+1) (hev : Even e)
    (he : e+1 = k*n) (hk : 1 < k) (hn : 1 < n) :
    ∃ A B : ℕ, 1 < A ∧ 1 < B ∧
      sigma 1 (q^e) / p^(sigma 1 (q^e)).factorization p = A*B := by
  have hko := hev.add_one.of_dvd_nat (show k ∣ e+1 by rw [he]; exact dvd_mul_right _ _)
  have hno := hev.add_one.of_dvd_nat (show n ∣ e+1 by rw [he]; exact dvd_mul_left _ _)
  have hke : Even (k-1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hko; omega)
  have hgt : ∀ x : ℕ, x ≠ 0 → (∀ b : ℕ, x ≠ p^b) → 1 < x / p^x.factorization p := by
    intro x hx h
    have hprod := Nat.ordProj_mul_ordCompl_eq_self x p
    by_contra! hle
    rcases Nat.eq_zero_or_pos (x / p^x.factorization p) with hz | hpos
    · rw [hz,mul_zero] at hprod
      exact hx hprod.symm
    · rw [show x / p^x.factorization p = 1 by omega,mul_one] at hprod
      exact h _ hprod.symm
  have hA := hgt (sigma 1 (q^(k-1))) (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
    (fun _ => pure_no_plus hp hp4 hq hq2 (by omega) hke hd)
  have hB := hgt (∑ i ∈ Finset.range n, (q^k)^i)
    (Finset.sum_pos (fun i _ => pow_pos (pow_pos hq.pos k) i)
      ⟨0,Finset.mem_range.mpr (show 0 < n by omega)⟩).ne'
    (fun _ => power_sum_no_plus hq hq2 hk hn hno hd)
  exact ⟨_,_,hA,hB,by rw [split_length_product hq hk he, Nat.ordCompl_mul]⟩

theorem prime_residual_length {p M q d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p^d+1)
    (he : 0 < M.factorization q) (hev : Even (M.factorization q))
    (hr : (residual p M q).Prime) : (M.factorization q+1).Prime := by
  by_contra h
  obtain ⟨k,hk,hk2,hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ M.factorization q+1)).mp h
  obtain ⟨n,hn⟩ := hk
  have hn2 : 1 < n := by
    by_contra! hle
    have hle' := Nat.mul_le_mul_left k hle
    rw [mul_one] at hle'
    omega
  obtain ⟨A,B,hA,hB,heq⟩ := plus_split_residual hp hp4 hq hq2 hd hev hn hk2 hn2
  exact Nat.not_prime_of_mul_eq heq.symm hA.ne' hB.ne' hr

end FormalDerivativeSylvester.EulerSupplier
