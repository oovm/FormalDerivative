import FormalDerivativeSzpiro.LocalData
import FormalDerivativeSzpiro.FibreComparison

/-! Global excess at a fixed rational j. The two wild places retain
their full denominator orders; only a bounded difference is lost. -/
namespace FormalDerivative.Szpiro

open WeierstrassCurve IsDedekindDomain
open scoped WithZero Classical

abbrev qPlace (p : Nat.Primes) := rationalPlace p.property

private theorem qPlace_injective : Function.Injective qPlace := by
  intro p q h
  have dvd (r s : Nat.Primes) (he : qPlace r = qPlace s) : (r : ℕ) ∣ (s : ℕ) := by
    rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton]
    change ((s : ℕ) : ℤ) ∈ (qPlace r).asIdeal
    rw [he]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact Subtype.ext (Nat.dvd_antisymm (dvd p q h) (dvd q p h.symm))

noncomputable def primeExcess (L : ℝ) (E : WeierstrassCurve ℚ) (p : Nat.Primes) : ℝ :=
  ((minDiscOrd (qPlace p) E : ℝ) - L * condExp (qPlace p) E) * Real.log (p : ℕ)

noncomputable def totalExcess (L : ℝ) (E : WeierstrassCurve ℚ) : ℝ :=
  ∑ᶠ p : Nat.Primes, primeExcess L E p

theorem excess_finite (L : ℝ) (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Function.HasFiniteSupport (primeExcess L E) := by
  have h := (finite_bad_places (A := ℤ) E).preimage qPlace_injective.injOn
  refine h.subset ?_
  intro p hp
  change minDiscOrd (qPlace p) E ≠ 0
  intro hd
  have hf := (condExp_eq_zero_iff (qPlace p) E).mpr hd
  exact hp (by simp [primeExcess, hd, hf])

theorem twelve_bound (p : Nat.Primes) :
    -WithZero.log ((qPlace p).valuation ℚ 12) ≤ 2 := by
  have hd := rational_valuation_int p.property (show (12 : ℤ) ≠ 0 by decide)
  norm_num only [Int.cast_ofNat] at hd
  rw [qPlace, hd, WithZero.log_exp, neg_neg]
  have hn : ¬ (p : ℕ)^3 ∣ 12 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 12) h
    have h2 := p.property.two_le
    by_cases he : (p : ℕ) = 2
    · rw [he] at h; norm_num at h
    · have h3 : 3 ≤ (p : ℕ) := by omega
      have h27 := Nat.pow_le_pow_left h3 3
      omega
  rw [p.property.pow_dvd_iff_le_factorization (by decide : (12 : ℕ) ≠ 0)] at hn
  change ((12 : ℕ).factorization p : ℤ) ≤ 2
  omega

theorem q_denominator_bounds (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j / 1728 ≠ 0) (hj' : E.j / 1728 ≠ 1) (p : Nat.Primes) :
    let n := max 0 (WithZero.log ((qPlace p).valuation ℚ (E.j / 1728)))
    n - 6 ≤ (minDiscOrd (qPlace p) E : ℤ) ∧ (minDiscOrd (qPlace p) E : ℤ) ≤ n + 17 := by
  let P := qPlace p
  obtain ⟨C,hm,hd,_⟩ := realized_local_data P E
  have ht : (C • E).j = E.j := by rw [variableChange_j]
  have hh := elliptic_denominator_window (P.valuation ℚ).valuationSubring (by norm_num)
    (C • E) hm (by rw [ht]; intro h; exact hj (by rw [h,zero_div]))
    (by rw [ht]; intro h; exact hj' (by rw [h]; norm_num))
  dsimp only at hh ⊢
  simp only [place_dvr_valuation, ht, hd, WithZero.log_exp, neg_neg] at hh
  have h2 := twelve_bound p
  unfold P at *
  omega

def exceptionalPrimes : Finset Nat.Primes :=
  {⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩}

theorem small_mem (p : Nat.Primes) (h : ¬ 5 ≤ (p : ℕ)) : p ∈ exceptionalPrimes := by
  have h2 := p.property.two_le
  have h4 : (p : ℕ) ≠ 4 := by
    intro he
    have hh := p.property
    rw [he] at hh
    norm_num at hh
  rcases (show (p : ℕ) = 2 ∨ (p : ℕ) = 3 by omega) with h | h
  · rw [show p = (⟨2,Nat.prime_two⟩ : Nat.Primes) from Subtype.ext h]
    exact Finset.mem_insert_self _ _
  · rw [show p = (⟨3,Nat.prime_three⟩ : Nat.Primes) from Subtype.ext h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

noncomputable def exceptionalCost (L : ℝ) (p : Nat.Primes) : ℝ :=
  if p ∈ exceptionalPrimes then (23 + 2*L) * Real.log (p : ℕ) else 0

theorem cost_finite (L : ℝ) : Function.HasFiniteSupport (exceptionalCost L) := by
  refine exceptionalPrimes.finite_toSet.subset ?_
  intro p hp
  by_contra h
  exact hp (by simp [exceptionalCost, show p ∉ exceptionalPrimes from h])

theorem log_prime_nonneg (p : Nat.Primes) : 0 ≤ Real.log (p : ℕ) :=
  Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)

theorem cost_nonneg (L : ℝ) (hL : 6 ≤ L) (p : Nat.Primes) :
    0 ≤ exceptionalCost L p := by
  unfold exceptionalCost
  split
  · exact mul_nonneg (by linarith) (log_prime_nonneg p)
  · exact le_rfl

private theorem exceptional_bound (L : ℝ) (hL : 6 ≤ L)
    (E E₀ : WeierstrassCurve ℚ) [E.IsElliptic] [E₀.IsElliptic]
    (hz : E₀.j / 1728 ≠ 0) (hz' : E₀.j / 1728 ≠ 1)
    (he : E.j / 1728 = E₀.j / 1728) (p : Nat.Primes) (hp : p ∈ exceptionalPrimes) :
    primeExcess L E p ≤ primeExcess L E₀ p + exceptionalCost L p := by
  have h := (q_denominator_bounds E (he ▸ hz) (he ▸ hz') p).2
  rw [he] at h
  have h0 := (q_denominator_bounds E₀ hz hz' p).1
  have hd : (minDiscOrd (qPlace p) E : ℝ) ≤ minDiscOrd (qPlace p) E₀ + (23 : ℝ) := by
    exact_mod_cast (show minDiscOrd (qPlace p) E ≤ minDiscOrd (qPlace p) E₀ + 23 by omega)
  have hf : (condExp (qPlace p) E₀ : ℝ) ≤ 2 := by exact_mod_cast condExp_le_two (qPlace p) E₀
  have hpos : 0 ≤ L := by linarith
  have hmul := mul_le_mul_of_nonneg_left hf hpos
  have hnonneg : 0 ≤ L * condExp (qPlace p) E := by positivity
  rw [primeExcess, primeExcess, exceptionalCost, ite_eq_left hp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (log_prime_nonneg p)

/-- A single curve represents the entire j-fibre at every slope.
The error is supported at 2 and 3 and independent of j or either curve. -/
theorem global_fibre_extremal (z : ℚ) (hz : z ≠ 0) (hz' : z ≠ 1) :
    ∃ (E₀ : WeierstrassCurve ℚ) (_ : E₀.IsElliptic), E₀.j / 1728 = z ∧
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j / 1728 = z →
    ∀ L : ℝ, 6 ≤ L → totalExcess L E ≤ totalExcess L E₀ +
      ∑ p ∈ exceptionalPrimes, (23 + 2*L) * Real.log (p : ℕ) := by
  obtain ⟨E₀,hE₀,he₀,hall⟩ := rational_fibre_extremal z hz hz'
  refine ⟨E₀,hE₀,he₀,?_⟩
  intro E hE he L hL
  have hpoint (p : Nat.Primes) :
      primeExcess L E p ≤ primeExcess L E₀ p + exceptionalCost L p := by
    by_cases h5 : 5 ≤ (p : ℕ)
    · obtain ⟨d₀,f₀,d,f,h₀,h,hf,hd⟩ := hall E he p p.property h5
      obtain ⟨rfl,rfl⟩ := h.local_data
      obtain ⟨rfl,rfl⟩ := h₀.local_data
      have hf' : (condExp (qPlace p) E₀ : ℝ) ≤ condExp (qPlace p) E := by exact_mod_cast hf
      have hd' : (minDiscOrd (qPlace p) E : ℝ) - minDiscOrd (qPlace p) E₀ ≤
          6 * ((condExp (qPlace p) E : ℝ) - condExp (qPlace p) E₀) := by
        exact_mod_cast hd
      have ht := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hf')
      apply le_add_of_le_of_nonneg _ (cost_nonneg L hL p)
      unfold primeExcess
      exact mul_le_mul_of_nonneg_right (by linarith) (log_prime_nonneg p)
    · exact exceptional_bound L hL E E₀ (by rwa [he₀]) (by rwa [he₀])
        (he.trans he₀.symm) p (small_mem p h5)
  have ht := finsum_le_finsum (excess_finite L E)
    ((excess_finite L E₀).add (cost_finite L)) hpoint
  have hsub : Function.support (exceptionalCost L) ⊆ (exceptionalPrimes : Set Nat.Primes) := by
    intro p hp
    by_contra h
    exact hp (by simp [exceptionalCost, show p ∉ exceptionalPrimes from h])
  simp only [Pi.add_apply] at ht
  rw [finsum_add_distrib (excess_finite L E₀) (cost_finite L),
    finsum_eq_sum_of_support_subset _ hsub] at ht
  have heq : ∑ p ∈ exceptionalPrimes, exceptionalCost L p =
      ∑ p ∈ exceptionalPrimes, (23 + 2*L) * Real.log (p : ℕ) :=
    Finset.sum_congr rfl (fun p hp => by simp [exceptionalCost,hp])
  rw [heq] at ht
  exact ht

end FormalDerivative.Szpiro
