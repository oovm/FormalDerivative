import FormalDerivativeRiemann.DedekindStripReflection

/-! Fixed and moved roots partition the degree at each prime. Adding the
two channel identities therefore recovers one copy of the rational prime
weight, even after averaging the generators of each cyclic subgroup. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [NumberField K]

theorem generator_prime_total (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {p : ℕ} (ht : frobThreshold θ < p) :
    (∑ g : (minpoly ℚ (θ:K)).Gal, generatorLogWeight g p) =
      if p.Prime then Real.log p * ((p:ℝ)-1)/(p:ℝ)^2 else 0 := by
  by_cases hp : p.Prime
  · rw [ite_eq_left hp]
    let P := minpoly ℚ (θ:K)
    have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
    have hw (m : Bool) :
        (∑ g : P.Gal, (channelMultiplicity P m g : ℝ) * generatorLogWeight g p) =
          (primeChannel K m p : ℝ) * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2 :=
      (channel_generator_average (P := P) m (fun g => placeLogWeight g p)).trans
        (channelWeight_eq θ he hd m hp ht)
    have hc (g : P.Gal) : (channelMultiplicity P false g : ℝ) +
        (channelMultiplicity P true g : ℝ) = (Module.finrank ℚ K : ℝ) := by
      simp only [channelMultiplicity, Bool.false_eq_true, ite_false, ite_true, ← Nat.cast_add]
      rw [Nat.add_sub_of_le (permutationMultiplicity_le hi g), hd]
    have ha := congrArg₂ (· + ·) (hw false) (hw true)
    rw [← sum_add_distrib] at ha
    simp only [← add_mul, hc, ← Finset.mul_sum, primeChannel, Bool.false_eq_true, ite_false,
      ite_true, Nat.cast_sub (linearMultiplicity_le K hp)] at ha
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr
      (Module.finrank_pos (R := ℚ) (M := K)).ne' : (Module.finrank ℚ K : ℝ) ≠ 0)
    rw [ha]
    ring
  · simp [generatorLogWeight, placeLogWeight, placePrimeMass, hp]

theorem generator_endpoint_total (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : 0 < p) (ht : q * frobThreshold θ ≤ (p:ℝ)) :
    (∑ g : (minpoly ℚ (θ:K)).Gal, primeEndpointSum g q p) =
      ∑ k ∈ scaledInterval 1 q (q / (p:ℝ)),
        if k.Prime then Real.log k * ((k:ℝ)-1)/(k:ℝ)^2 else 0 := by
  refine Eq.trans (Finset.sum_comm (f := fun (g : (minpoly ℚ (θ:K)).Gal)
    (k : ℕ) => generatorLogWeight g k) (s := univ)
      (t := scaledInterval 1 q (q / (p:ℝ)))) ?_
  refine sum_congr rfl fun k hk => generator_prime_total θ he hd ?_
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left
    (ht.trans_lt ((mem_primeEndpoint hq hp).mp hk).1) (zero_lt_one.trans hq).le)

theorem rational_endpoint_total (α : 𝓞 ℚ) (ha : 0 < α.exponent)
    (hd : (minpoly ℚ (α:ℚ)).natDegree = Module.finrank ℚ ℚ)
    (g : (minpoly ℚ (α:ℚ)).Gal) {q : ℝ} (hq : 1 < q) {p : ℕ}
    (hp : 0 < p) (ht : q * frobThreshold α ≤ (p:ℝ)) :
    Fintype.card (minpoly ℚ (α:ℚ)).Gal = 1 ∧
    primeEndpointSum g q p = ∑ k ∈ scaledInterval 1 q (q / (p:ℝ)),
      if k.Prime then Real.log k * ((k:ℝ)-1)/(k:ℝ)^2 else 0 := by
  let P := minpoly ℚ (α:ℚ)
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (α:ℚ))
  have hc := card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ)))
  have hone : Fintype.card (P.rootSet ℂ) = 1 := by
    rw [hc, hd, Module.finrank_self]
  have : Subsingleton (P.rootSet ℂ) := Fintype.card_le_one_iff_subsingleton.mp hone.le
  have : Subsingleton P.Gal := ⟨fun a b => Polynomial.Gal.galActionHom_injective P ℂ
    (Equiv.ext fun _ => Subsingleton.elim _ _)⟩
  let : Unique P.Gal := ⟨⟨g⟩, fun _ => Subsingleton.elim _ _⟩
  refine ⟨Fintype.card_unique, ?_⟩
  exact (Fintype.sum_unique (fun t : P.Gal => primeEndpointSum t q p)).symm.trans
    (generator_endpoint_total α ha hd hq hp ht)

end FormalDerivativeRiemann.Dedekind
