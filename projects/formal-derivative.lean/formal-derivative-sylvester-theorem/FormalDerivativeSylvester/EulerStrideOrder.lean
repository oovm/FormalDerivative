import FormalDerivativeSylvester.EulerPlusLength

/-!
# Valuation at the base of a pure strided block

A block of stride k equal to p^b gives the exact valuation k at q
of p^b - 1. Lifting once bounds the entire Euler return to q.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem pure_stride_exact {p q k n b : ℕ} (hq : q.Prime) (hk : 0 < k) (hn : 1 < n)
    (hb : (∑ i ∈ Finset.range n, (q^k)^i) = p^b) :
    1 < p^b ∧ q ∣ p^b-1 ∧ (p^b-1).factorization q = k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let B := ∑ i ∈ Finset.range l, (q^k)^i
  have hB : 0 < B := Finset.sum_pos (fun i _ => pow_pos (pow_pos hq.pos k) i)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hs : p^b = q^k*B+1 := by
    rw [← hb,Finset.sum_range_succ',pow_zero]
    unfold B
    rw [Finset.mul_sum]
    simp only [pow_succ']
  have hnq : ¬ q ∣ B := by
    have hn : 0 < l := by omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    unfold B
    rw [hm,Finset.sum_range_succ',pow_zero,← ZMod.natCast_eq_zero_iff,
      Nat.cast_add,Nat.cast_sum,Nat.cast_one]
    let : Fact q.Prime := ⟨hq⟩
    simp [pow_succ,zero_pow hk.ne']
  rw [hs,Nat.add_sub_cancel]
  refine ⟨Nat.lt_add_of_pos_left (Nat.mul_pos (pow_pos hq.pos k) hB),
    dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _,?_⟩
  rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hB.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnq,add_zero,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,hq.factorization_self,mul_one]

theorem pure_stride_order {p q k n b a j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (ha : a+1 = 2*j) (hk : 0 < k) (hn : 1 < n)
    (hb : (∑ i ∈ Finset.range n, (q^k)^i) = p^b) :
    (sigma 1 (p^a)).factorization q + (p-1).factorization q ≤ k + j.factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨hlt,hd,he⟩ := pure_stride_exact hq hk hn hb
  have hnx : ¬ q ∣ p^b := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel hlt.le]))
  have hl := Nat.multiplicity_pow_sub_pow (hq.odd_of_ne_two hq2) hlt hd hnx (Nat.succ_ne_zero a)
  have hn2 : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  rw [one_pow, ← Nat.factorization_def _ hq, ← Nat.factorization_def _ hq,
    ← Nat.factorization_def _ hq, he, Nat.succ_eq_add_one, ha,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by omega : j ≠ 0),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn2,zero_add,← ha,← pow_mul,mul_comm b,pow_mul] at hl
  have hx : 1 < (p^(a+1))^b := by rw [← pow_mul,mul_comm,pow_mul]; exact one_lt_pow₀ hlt (Nat.succ_ne_zero _)
  have hy := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  have hh := (Nat.factorization_le_iff_dvd (Nat.sub_pos_of_lt hy).ne'
    (Nat.sub_pos_of_lt hx).ne').mpr
    (show p^(a+1)-1 ∣ (p^(a+1))^b-1 by simpa using Nat.sub_dvd_pow_sub_pow (p^(a+1)) 1 b) q
  have hg := geom_sum_mul_of_one_le (n := a+1) hp.one_lt.le
  rw [← sigma_one_apply_prime_pow hp] at hg
  rw [← hl]
  have hleft : (p^(a+1)-1).factorization q =
      (sigma 1 (p^a)).factorization q + (p-1).factorization q := by
    rw [← hg, Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero a hp.ne_zero)).ne'
      (Nat.sub_pos_of_lt hp.one_lt).ne',Finsupp.add_apply]
  rw [← hleft]
  exact hh

end FormalDerivativeSylvester.EulerSupplier
