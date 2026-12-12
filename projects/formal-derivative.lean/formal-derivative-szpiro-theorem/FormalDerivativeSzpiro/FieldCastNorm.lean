import FormalDerivativeSzpiro.FieldSixthBound
import FormalDerivativeSzpiro.FactorBudget

/-! Local orders of a rational integer, including ramified places. -/
namespace FormalDerivative.Szpiro.FieldProfile
open IsDedekindDomain NumberField
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]

noncomputable def castTerm (n : ℕ) (P : Place K) : ℝ :=
  (ord P (n : K) : ℝ) * weight P

theorem cast_finite {n : ℕ} (hn : n ≠ 0) :
    Function.HasFiniteSupport (castTerm (K := K) n) := by
  refine (finite_nonunit (by exact_mod_cast hn : (n:K) ≠ 0)).subset ?_
  intro P hp h
  exact hp (by simp [castTerm,ord,h])

theorem cast_order (P : Place K) {n : ℕ} (hn : n ≠ 0) :
    ord P (n:K) = ((Associates.mk P.asIdeal).count
      (Associates.mk (Ideal.span {(n : 𝓞 K)})).factors : ℤ) := by
  unfold ord
  rw [← map_natCast (algebraMap (𝓞 K) K) n, P.valuation_of_algebraMap,
    P.intValuation_if_neg (by exact_mod_cast hn : (n:𝓞 K) ≠ 0), WithZero.log_exp, neg_neg]

theorem cast_nonneg (P : Place K) {n : ℕ} (hn : n ≠ 0) : 0 ≤ ord P (n:K) := by
  rw [cast_order P hn]
  exact Int.natCast_nonneg _

/-- Ramification occurs in the order, not in the logarithmic weight. -/
theorem cast_sum (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : n ≠ 0) :
    (∑ᶠ P : Place K, castTerm n P) = (Module.finrank ℚ K : ℝ) * Real.log n := by
  let I := Ideal.span {(n : 𝓞 K)}
  have hi : I ≠ 0 := by
    have h : (n : 𝓞 K) ≠ 0 := by exact_mod_cast hn
    simpa [I] using h
  let S := (finite_nonunit (by exact_mod_cast hn : (n:K) ≠ 0)).toFinset
  have out (P : Place K) (hp : P ∉ S) : ord P (n:K) = 0 := by
    have h : P.valuation K (n:K) = 1 := by simpa [S] using hp
    simp [ord,h]
  have hs : Function.support (castTerm (K := K) n) ⊆ ↑S := by
    intro P hp
    by_contra hx
    exact hp (by simp [castTerm,out P hx])
  have hm (P : Place K) : P.maxPowDividing I = P.asIdeal ^ (ord P (n:K)).toNat := by
    rw [cast_order P hn,Int.toNat_natCast]
    rfl
  have hp : Function.mulSupport (fun P : Place K => P.maxPowDividing I) ⊆ ↑S := by
    intro P h
    by_contra hx
    exact h (by simp [hm,out P hx])
  have he := Ideal.finprod_heightOneSpectrum_factorization hi
  rw [finprod_eq_prod_of_mulSupport_subset _ hp] at he
  simp only [hm] at he
  have h := norm_log S (fun P => (ord P (n:K)).toNat)
  rw [he,show I = Ideal.span {(n:𝓞 K)} from rfl,Ideal.absNorm_span_natCast,
    RingOfIntegers.rank,Nat.cast_pow,Real.log_pow] at h
  rw [finsum_eq_sum_of_support_subset _ hs,h]
  refine Finset.sum_congr rfl fun P _ => ?_
  unfold castTerm
  have heq : ((ord P (n:K)).toNat : ℝ) = (ord P (n:K) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (cast_nonneg P hn)
  rw [heq]

end FormalDerivative.Szpiro.FieldProfile
