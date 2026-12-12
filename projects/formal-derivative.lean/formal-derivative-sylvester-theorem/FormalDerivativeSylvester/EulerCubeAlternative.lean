import FormalDerivativeSylvester.EulerOrderResidual

/-!
# The cube alternative for the first Euler block

At every prime of D = (p+1)/2 that supplies p, the full valuation of D
costs at least three times as much in M. If no prime is one-way, all of
D has odd order modulo p, as does 2. Both tests use the same full powers.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

/-- A missing factor of D³ identifies a non-supplier without any
hypothesis on the order of two or on the size of the Euler exponent. -/
theorem cube_defect {p M D : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hD : 2*D = p+1) (hM : M ≠ 0) (hbad : ¬ D^3 ∣ M) :
    ∃ q ∈ D.primeFactors, q ≠ 2 ∧ M.factorization q < 3 * D.factorization q ∧
      ¬ p ∣ sigma 1 (q ^ M.factorization q) := by
  have hD0 : D ≠ 0 := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero 3 hD0) hM] at hbad
  push Not at hbad
  obtain ⟨q,hq,hlt⟩ := hbad
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hlt
  have hd := (hq.dvd_iff_one_le_factorization hD0).mpr (by omega)
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  refine ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,hD0⟩,hq2,hlt,?_⟩
  intro hs
  have hpow : q ^ D.factorization q ∣ p+1 := by
    rw [← hD]
    exact dvd_mul_of_dvd_right (Nat.ordProj_dvd D q) _
  exact (not_le_of_gt hlt) (return_cost (hp.odd_of_ne_two (by omega)) hq hq2 hs hpow)

/-- For any Euler prime, either there is a specified one-way factor of
(p+1)/2, or both the cube divisibility and the order test hold. -/
theorem cube_or_indirect {p M D L t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hD : 2*D = p+1) (hM : M ≠ 0) (hsq : IsSquare M) (hL : p-1 = 2^t*L) :
    (D^3 ∣ M ∧ (2 : ZMod p)^L = 1) ∨
    ∃ q ∈ D.primeFactors, q ≠ 2 ∧ ¬ p ∣ sigma 1 (q ^ M.factorization q) := by
  by_cases h : D^3 ∣ M
  · by_cases htwo : (2 : ZMod p)^L = 1
    · exact Or.inl ⟨h,htwo⟩
    obtain ⟨q,hq,hq2,hd,_,_,hn⟩ := order_witness hp hp4 (by decide : Odd 1) hL htwo
    rw [pow_one, ← hD] at hd
    have hqd := ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left hd
    have he : Even (M.factorization q) := by
      obtain ⟨m,rfl⟩ := hsq
      rw [← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
    exact Or.inr ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqd,by omega⟩,hq2,hn _ he⟩
  · obtain ⟨q,hq,hq2,_,hd⟩ := cube_defect hp hp4 hD hM h
    exact Or.inr ⟨q,hq,hq2,hd⟩

end FormalDerivativeSylvester.EulerSupplier
