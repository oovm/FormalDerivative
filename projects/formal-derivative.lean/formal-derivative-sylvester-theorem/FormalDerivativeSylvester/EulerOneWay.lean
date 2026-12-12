import FormalDerivativeSylvester.EulerSupplier
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# One-way prime factors of the Euler sum

An odd order at the Euler prime forces a square. In the opposite direction
the plus half of the Euler sum forces minus one. For p = 5 mod 8 a prime
of type 3 mod 4 occurs to odd multiplicity in that very half.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem supplier_square {p q e : ℕ} (hq : q.Prime) (he : Even e)
    (hd : p ∣ sigma 1 (q^e)) : IsSquare (q : ZMod p) := by
  have h := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_lt.le, ← sigma_one_apply_prime_pow hq] at h
  have hpow : (q : ZMod p)^(e+1) = 1 := by
    rw [← Nat.cast_pow, ← h, Nat.cast_add, Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul, zero_add, Nat.cast_one]
  obtain ⟨k, hk⟩ := he
  refine ⟨(q : ZMod p)^(k+1), ?_⟩
  rw [← pow_add, show k+1+(k+1)=e+1+1 by omega, pow_succ _ (e+1), hpow, one_mul]

/-- No even exponent at q can return even one factor of p. -/
theorem plus_no_supply {p q j : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq4 : q % 4 = 3) (hd : q ∣ p^j+1)
    {e : ℕ} (he : Even e) : ¬ p ∣ sigma 1 (q^e) := by
  intro hs
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hsq : IsSquare (p : ZMod q) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := q)
      hp4 (by omega)).mp (supplier_square hq he hs)
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hx
  have hn := hsq.pow j
  rw [eq_neg_of_add_eq_zero_left hx] at hn
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hn) hq4

private theorem odd_three_factor {n : ℕ} (hn : n % 4 = 3) :
    ∃ q ∈ n.primeFactors, q % 4 = 3 ∧ Odd (n.factorization q) := by
  by_contra! h
  have hv : (∏ q ∈ n.primeFactors, q ^ n.factorization q) ≡ 1 [MOD 4] := by
    apply Finset.prod_induction _ (fun t => t ≡ 1 [MOD 4])
    · intro a b ha hb
      simpa using ha.mul hb
    · exact Nat.ModEq.refl _
    intro q hq
    have hqd := (Nat.mem_primeFactors.mp hq).2.1
    have hq2 : q ≠ 2 := by
      intro he
      subst q
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    have ho := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2)
    by_cases h1 : q % 4 = 1
    · have hc : q ≡ 1 [MOD 4] := h1
      simpa using hc.pow (n.factorization q)
    · have h3 : q % 4 = 3 := by omega
      obtain ⟨k,hk⟩ := h q hq h3
      have hc : q^2 ≡ 1 [MOD 4] := by
        have hx : q ≡ 3 [MOD 4] := h3
        exact (hx.pow 2).trans (by decide)
      rw [hk, ← two_mul, pow_mul]
      simpa using hc.pow k
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)] at hv
  change n % 4 = 1 at hv
  omega

/-- This witness depends only on p and the Euler half-length, not on a
chosen support or on a factorization of the residual square. -/
theorem one_way_witness {p j : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) (hj : Odd j) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ p^j+1 ∧
      Odd ((p^j+1).factorization q) ∧
      ∀ e : ℕ, Even e → ¬ p ∣ sigma 1 (q^e) := by
  have hp4 : p % 4 = 1 := by omega
  have h5 : p^j ≡ 5 [MOD 8] := by
    obtain ⟨k,hk⟩ := hj
    have h : p ≡ 5 [MOD 8] := hp8
    have h2 : p^2 ≡ 1 [MOD 8] := (h.pow 2).trans (by decide)
    rw [hk, pow_succ, pow_mul]
    simpa using (h2.pow k).mul h
  change p^j % 8 = 5 at h5
  let n := (p^j+1)/2
  have hn : n % 4 = 3 := by unfold n; omega
  have hn2 : p^j+1 = 2*n := by unfold n; omega
  obtain ⟨q,hq,h3,ho⟩ := odd_three_factor hn
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hd : q ∣ p^j+1 := by rw [hn2]; exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hq).2.1 _
  have hq2 : ¬ q ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  refine ⟨q,hqp,h3,hd,?_,fun _ he => plus_no_supply hp hp4 hqp h3 hd he⟩
  rw [hn2, Nat.factorization_mul (by decide) (by omega : n ≠ 0), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hq2, zero_add]
  exact ho

end FormalDerivativeSylvester.EulerSupplier
