import FormalDerivativeSzpiro.GlobalExcess

/-! The arithmetic excess uses only the prime factorization of a single
primitive signed difference. Both comparisons have a uniform error. -/
namespace FormalDerivative.Szpiro

open WeierstrassCurve
open scoped WithZero Classical

structure PrimitiveDifference where
  A : ℤ
  B : ℤ
  C : ℤ
  ha : A ≠ 0
  hb : B ≠ 0
  hc : C ≠ 0
  cop : IsCoprime A B
  rel : A - B = C

namespace PrimitiveDifference

variable (T : PrimitiveDifference)

def z : ℚ := (T.A : ℚ) / T.C

theorem z_ne_zero : T.z ≠ 0 :=
  div_ne_zero (by exact_mod_cast T.ha) (by exact_mod_cast T.hc)

theorem z_ne_one : T.z ≠ 1 := by
  intro h
  have he : T.A = T.C := by
    exact_mod_cast (div_eq_one_iff_eq (by exact_mod_cast T.hc : (T.C : ℚ) ≠ 0)).mp h
  have hr := T.rel
  exact T.hb (by omega)

theorem of_rational (x : ℚ) (hx : x ≠ 0) (hx' : x ≠ 1) :
    ∃ t : PrimitiveDifference, t.z = x := by
  let A := x.num
  let C : ℤ := x.den
  have hc : C ≠ 0 := Int.natCast_ne_zero.mpr x.den_ne_zero
  have hq : (A : ℚ) / C = x := by simpa only [A, C, Int.cast_natCast] using x.num_div_den
  have ha : A ≠ 0 := fun he => hx (by rw [← hq, he]; simp)
  have hb : A-C ≠ 0 := by
    intro he
    apply hx'
    rw [← hq, sub_eq_zero.mp he, div_self (by exact_mod_cast hc : (C : ℚ) ≠ 0)]
  have hAC : IsCoprime A C := x.isCoprime_num_den
  obtain ⟨u,v,huv⟩ := hAC
  have hab : IsCoprime A (A-C) := ⟨u+v,-v,by linear_combination huv⟩
  exact ⟨⟨A,A-C,C,ha,hb,hc,hab,sub_sub_cancel _ _⟩,hq⟩

def disc (p : Nat.Primes) : ℤ :=
  intOrder p T.C + profileShift (intOrder p T.A) (intOrder p T.B)

def charge (p : Nat.Primes) : ℤ :=
  profileCharge (intOrder p T.A) (intOrder p T.B) (intOrder p T.C)

noncomputable def term (L : ℝ) (p : Nat.Primes) : ℝ :=
  ((T.disc p : ℝ) - L * T.charge p) * Real.log (p : ℕ)

noncomputable def excess (L : ℝ) : ℝ := ∑ᶠ p, T.term L p

theorem pole_eq (p : Nat.Primes) :
    max 0 (WithZero.log ((qPlace p).valuation ℚ T.z)) = intOrder p T.C := by
  have hp := primitive_integer_orders p.property T.cop T.rel
  unfold primitiveOrders at hp
  rw [z, map_div₀, qPlace, rational_valuation_int p.property T.ha,
    rational_valuation_int p.property T.hc, ← WithZero.exp_sub, WithZero.log_exp]
  omega

theorem term_finite (L : ℝ) : Function.HasFiniteSupport (T.term L) := by
  have h (x : ℤ) : {p : Nat.Primes | intOrder p x ≠ 0}.Finite := by
    have hs := x.natAbs.factorization.support.finite_toSet.preimage
      (Subtype.val_injective (p := Nat.Prime)).injOn
    refine hs.subset ?_
    intro p hp
    change (p : ℕ) ∈ x.natAbs.factorization.support
    exact Finsupp.mem_support_iff.mpr (by
      intro h0
      exact hp (by simp [intOrder,h0]))
  refine ((h T.A |>.union (h T.B)).union (h T.C)).subset ?_
  intro p hp
  by_contra h0
  simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, not_or, not_not] at h0
  exact hp (by simp [term,disc,charge,h0.1.1,h0.1.2,h0.2,profileShift,profileCharge])

private theorem discrepancy (L : ℝ) (hL : 6 ≤ L) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (he : E.j / 1728 = T.z) (p : Nat.Primes) (hp : p ∈ exceptionalPrimes) :
    primeExcess L E p ≤ T.term L p + exceptionalCost L p ∧
      T.term L p ≤ primeExcess L E p + exceptionalCost L p := by
  have hh := q_denominator_bounds E (he ▸ T.z_ne_zero) (he ▸ T.z_ne_one) p
  dsimp only at hh
  rw [he, T.pole_eq] at hh
  obtain ⟨hs0,hs12,_,_,_,hch⟩ :=
    profile_attained _ _ _ (primitive_integer_orders p.property T.cop T.rel)
  have hd : (minDiscOrd (qPlace p) E : ℝ) ≤ T.disc p + (23 : ℝ) := by
    exact_mod_cast (show (minDiscOrd (qPlace p) E : ℤ) ≤ T.disc p + 23 by unfold disc; omega)
  have hd' : (T.disc p : ℝ) ≤ minDiscOrd (qPlace p) E + (23 : ℝ) := by
    exact_mod_cast (show T.disc p ≤ (minDiscOrd (qPlace p) E : ℤ) + 23 by unfold disc; omega)
  have hf : (condExp (qPlace p) E : ℝ) ≤ 2 := by exact_mod_cast condExp_le_two (qPlace p) E
  have ht : 0 ≤ T.charge p ∧ T.charge p ≤ 2 := by
    unfold charge
    rw [← hch]
    unfold orderCharge
    split_ifs <;> omega
  have ht0 : 0 ≤ (T.charge p : ℝ) := by exact_mod_cast ht.1
  have ht2 : (T.charge p : ℝ) ≤ 2 := by exact_mod_cast ht.2
  have hpos : 0 ≤ L := by linarith
  have h1 := mul_le_mul_of_nonneg_left hf hpos
  have h2 := mul_le_mul_of_nonneg_left ht2 hpos
  have h3 := mul_nonneg hpos ht0
  have h4 : 0 ≤ L * (condExp (qPlace p) E : ℝ) := by positivity
  simp only [primeExcess,term,exceptionalCost,ite_eq_left hp,← add_mul]
  constructor <;> exact mul_le_mul_of_nonneg_right (by linarith) (log_prime_nonneg p)

theorem curve_le (L : ℝ) (hL : 6 ≤ L) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (he : E.j / 1728 = T.z) :
    totalExcess L E ≤ T.excess L + ∑ᶠ p, exceptionalCost L p := by
  rw [excess, ← finsum_add_distrib (T.term_finite L) (cost_finite L)]
  apply finsum_le_finsum (excess_finite L E) ((T.term_finite L).add (cost_finite L))
  intro p
  by_cases h5 : 5 ≤ (p : ℕ)
  · obtain ⟨d,f,h,hf,hd⟩ :=
      rational_profile_dominates T.ha T.hb T.hc T.cop T.rel E he p.property h5
    obtain ⟨rfl,rfl⟩ := h.local_data
    have hf' : (T.charge p : ℝ) ≤ condExp (qPlace p) E := by exact_mod_cast hf
    have hd' : (minDiscOrd (qPlace p) E : ℝ) - T.disc p ≤
        6 * ((condExp (qPlace p) E : ℝ) - T.charge p) := by
      change (minDiscOrd (qPlace p) E : ℤ) - T.disc p ≤
        6 * ((condExp (qPlace p) E : ℤ) - T.charge p) at hd
      exact_mod_cast hd
    have ht := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hf')
    apply le_add_of_le_of_nonneg _ (cost_nonneg L hL p)
    unfold term primeExcess
    exact mul_le_mul_of_nonneg_right (by linarith) (log_prime_nonneg p)
  · exact (T.discrepancy L hL E he p (small_mem p h5)).1

theorem lift_le :
    ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic), E.j / 1728 = T.z ∧
      ∀ L : ℝ, 6 ≤ L → T.excess L ≤ totalExcess L E + ∑ᶠ p, exceptionalCost L p := by
  obtain ⟨E,hE,he,hall⟩ := simultaneous_minimal_lift T.ha T.hb T.hc T.cop T.rel
  refine ⟨E,hE,he,?_⟩
  intro L hL
  rw [totalExcess, ← finsum_add_distrib (excess_finite L E) (cost_finite L)]
  apply finsum_le_finsum (T.term_finite L) ((excess_finite L E).add (cost_finite L))
  intro p
  by_cases h5 : 5 ≤ (p : ℕ)
  · obtain ⟨hd,hf⟩ := (hall p p.property h5).local_data
    change T.disc p = (minDiscOrd (qPlace p) E : ℤ) at hd
    change T.charge p = (condExp (qPlace p) E : ℤ) at hf
    apply le_add_of_le_of_nonneg _ (cost_nonneg L hL p)
    simp only [term,hd,hf,Int.cast_natCast,primeExcess,le_refl]
  · exact (T.discrepancy L hL E he p (small_mem p h5)).2

end PrimitiveDifference

theorem nonspecial_excess_iff (L : ℝ) (hL : 6 ≤ L) :
    (∃ B : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j / 1728 ≠ 0 →
      E.j / 1728 ≠ 1 → totalExcess L E ≤ B) ↔
    (∃ B : ℝ, ∀ T : PrimitiveDifference, T.excess L ≤ B) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B + ∑ᶠ p, exceptionalCost L p, ?_⟩
    intro T
    obtain ⟨E,hE,he,h⟩ := T.lift_le
    exact (h L hL).trans (add_le_add_left (hB E (by rw [he]; exact T.z_ne_zero)
      (by rw [he]; exact T.z_ne_one)) _)
  · rintro ⟨B,hB⟩
    refine ⟨B + ∑ᶠ p, exceptionalCost L p, ?_⟩
    intro E hE h0 h1
    obtain ⟨T,hT⟩ := PrimitiveDifference.of_rational _ h0 h1
    exact (T.curve_le L hL E hT.symm).trans (add_le_add_left (hB T) _)

end FormalDerivative.Szpiro
