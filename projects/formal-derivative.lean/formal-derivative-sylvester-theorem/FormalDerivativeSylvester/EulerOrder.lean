import FormalDerivativeSylvester.EulerOneWay

/-!
# Detecting a one-way prime power by the order of two

For an even exponent e, a supplier q satisfies q^(e+1) = 1 modulo p.
Its residue is therefore killed by the odd part of p-1. We apply this
to the full prime-power factors of (p^j+1)/2, retaining their exponents.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- The exponent L may retain any number of the factors 2 in p - 1. -/
theorem supplier_odd_part {p q e L t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hL : p-1 = 2^t*L) (he : Even e) (hd : p ∣ sigma 1 (q^e)) :
    (q : ZMod p)^L = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hg := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_lt.le, ← sigma_one_apply_prime_pow hq] at hg
  have hpow : (q : ZMod p)^(e+1) = 1 := by
    rw [← Nat.cast_pow, ← hg, Nat.cast_add, Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul, zero_add, Nat.cast_one]
  have hne : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hpow
    exact zero_ne_one hpow
  have hodd : Odd (orderOf (q : ZMod p)) :=
    (show Odd (e+1) from he.add_one).of_dvd_nat (orderOf_dvd_of_pow_eq_one hpow)
  have hord := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  rw [hL] at hord
  exact orderOf_dvd_iff_pow_eq_one.mp
    (((Nat.coprime_two_left.mpr hodd).symm.pow_right t).dvd_of_dvd_mul_left hord)

/-- If the product does not have L-th power one, a full prime power
already fails the same test. -/
private theorem detect_power {p H L : ℕ} (hH : H ≠ 0) (hn : (H : ZMod p)^L ≠ 1) :
    ∃ q ∈ H.primeFactors, ((q : ZMod p)^H.factorization q)^L ≠ 1 := by
  by_contra! h
  apply hn
  have hx := Nat.prod_primeFactors_pow_factorization hH
  calc
    _ = (((∏ q ∈ H.primeFactors, q ^ H.factorization q : ℕ) : ZMod p))^L :=
      congrArg (fun n : ℕ => (n : ZMod p)^L) hx
    _ = 1 := by
      rw [Nat.cast_prod, ← Finset.prod_pow]
      exact Finset.prod_eq_one (fun q hq => by rw [Nat.cast_pow]; exact h q hq)

/-- The witness has a valuation constraint as well as a non-return.
No parity assumption on that valuation is made. -/
theorem order_witness {p j t L : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hj : Odd j)
    (hL : p-1 = 2^t*L) (htwo : (2 : ZMod p)^L ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p^j+1 ∧
      ((q : ZMod p)^((p^j+1).factorization q))^L ≠ 1 ∧
      ¬ 2^t ∣ (p^j+1).factorization q ∧
      ∀ e : ℕ, Even e → ¬ p ∣ sigma 1 (q^e) := by
  let : Fact p.Prime := ⟨hp⟩
  let H := (p^j+1)/2
  have h4 : p^j ≡ 1 [MOD 4] := by
    have h : p ≡ 1 [MOD 4] := hp4
    simpa using h.pow j
  change p^j % 4 = 1 at h4
  have hH : H % 2 = 1 := by unfold H; omega
  have h2H : 2 * H = p^j+1 := by unfold H; omega
  have hmul : (2 : ZMod p) * H = 1 := by
    have hz : j ≠ 0 := by have := Nat.odd_iff.mp hj; omega
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) h2H
    simpa [zero_pow hz] using hh
  have hn : (H : ZMod p)^L ≠ 1 := by
    intro h
    apply htwo
    simpa [mul_pow, h] using congrArg (fun x : ZMod p => x^L) hmul
  obtain ⟨q,hq,hbad⟩ := detect_power (by omega : H ≠ 0) hn
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    intro he
    rw [he] at hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hq2' : ¬q ∣ 2 := fun d => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp d)
  have hs : (p^j+1).factorization q = H.factorization q := by
    rw [← h2H, Nat.factorization_mul (by decide) (by omega : H ≠ 0), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq2', zero_add]
  have hne : (q : ZMod p) ≠ 0 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff q p).mp hz
    have hh := (ZMod.natCast_eq_zero_iff H p).mpr (dvd_trans h hd)
    rw [hh, mul_zero] at hmul
    exact zero_ne_one hmul
  refine ⟨q,hqp,hq2,by rw [← h2H]; exact dvd_mul_of_dvd_right hd _,by rwa [hs],?_,?_⟩
  · rw [hs]
    rintro ⟨k,hk⟩
    apply hbad
    rw [← pow_mul, hk, mul_right_comm, ← hL, pow_mul,
      ZMod.pow_card_sub_one_eq_one hne, one_pow]
  · intro e he hsup
    apply hbad
    rw [← pow_mul, mul_comm, pow_mul, supplier_odd_part hp hqp hL he hsup, one_pow]

end FormalDerivativeSylvester.EulerSupplier
