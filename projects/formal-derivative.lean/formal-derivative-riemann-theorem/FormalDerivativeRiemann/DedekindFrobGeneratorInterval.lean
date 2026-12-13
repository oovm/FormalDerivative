import FormalDerivativeRiemann.DedekindFrobCosetMean

/-! Average over all generators of the specified cyclic subgroup. The
normalization retains the per-element target even for nonconjugate generators. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Polynomial FormalDerivativeElementary Filter Finset Topology
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1400000

section
variable {L : Type*} [Field L] [NumberField L]
local notation "G" => (L ≃ₐ[ℚ] L)

noncomputable def sameGenerators (g : G) : Finset G :=
  univ.filter (fun h => Subgroup.zpowers h = Subgroup.zpowers g)

theorem sameGenerators_pos (g : G) : 0 < ((sameGenerators g).card : ℝ) := by
  exact_mod_cast (card_pos.mpr ⟨g, by simp [sameGenerators]⟩ : 0 < (sameGenerators g).card)

noncomputable def generatorThetaWeight (g : G) (p : ℕ) : ℝ :=
  ∑ h ∈ sameGenerators g, placePrimeMass L h p * Real.log p

theorem generator_theta_mean (hm : CosetMeans L) (g : G) :
    Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, generatorThetaWeight g p) / (n:ℝ))
      atTop (𝓝 ((sameGenerators g).card / (Module.finrank ℚ L : ℝ))) := by
  have h := generator_mean_of_cosets L hm (Subgroup.zpowers g)
  have reference : generatorMass (placeReference L).val (Subgroup.zpowers g) =
      (sameGenerators g).card / (Module.finrank ℚ L : ℝ) := by
    rw [generatorMass, ← sum_filter]
    change (∑ _h ∈ sameGenerators g, (1 : ℝ) / Module.finrank ℚ L) = _
    rw [sum_const, nsmul_eq_mul, mul_one_div]
  rw [reference] at h
  refine h.congr fun n => ?_
  rw [generatorMass, ← sum_filter]
  simp only [generatorThetaWeight, sameGenerators, placeThetaClass, ← sum_div]
  rw [sum_comm]

theorem generator_interval_of_cosets (hm : CosetMeans L) (g : G)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : c < (Real.log b - Real.log a) / Module.finrank ℚ L) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (sameGenerators g).card * c <
      ∑ h ∈ sameGenerators g, ∑ p ∈ scaledInterval a b s, placeLogWeight h p := by
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by exact_mod_cast Module.finrank_pos
  let w := fun p => ∑ h ∈ sameGenerators g, placeLogWeight h p
  have hw : ∀ᶠ k : ℕ in atTop, w k =
      if k.Prime then generatorThetaWeight g k * ((k:ℝ)-1)/(k:ℝ)^2 else 0 := by
    refine Eventually.of_forall fun k => ?_
    by_cases hp : k.Prime
    · simp only [w, generatorThetaWeight, ite_eq_left hp, placeLogWeight, sum_mul, sum_div]
    · simp [w, placeLogWeight, placePrimeMass, hp]
  have hn (p : ℕ) (hp : p.Prime) : 0 ≤ generatorThetaWeight g p := by
    let _ : Fact p.Prime := ⟨hp⟩
    refine sum_nonneg fun h _ => ?_
    unfold placePrimeMass
    rw [dite_eq_left hp]
    exact mul_nonneg (rationalPlaceMass_mem p h).1 (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have hc' : (sameGenerators g).card * c <
      ((sameGenerators g).card / (Module.finrank ℚ L : ℝ)) * (Real.log b - Real.log a) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hc (sameGenerators_pos g)
  filter_upwards [interval_weight_of_theta (div_pos (sameGenerators_pos g) hd) ha hab hn
    (generator_theta_mean hm g) hw hc'] with s hs
  rw [sum_comm]
  exact hs

end

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)
  (hi : Irreducible P)
local notation "L" => P.SplittingField

include hm hP hi in
theorem generator_interval_lower (g : L ≃ₐ[ℚ] L)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : c < (Real.log b - Real.log a) / Module.finrank ℚ L) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (sameGenerators g).card * c <
      ∑ h ∈ sameGenerators g, ∑ p ∈ scaledInterval a b s, placeLogWeight h p :=
  generator_interval_of_cosets (splitting_coset_means hm hP hi) g ha hab hc

include hm hP hi in
theorem exists_generator_interval (g : L ≃ₐ[ℚ] L)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : c < (Real.log b - Real.log a) / Module.finrank ℚ L) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ h : L ≃ₐ[ℚ] L, Subgroup.zpowers h = Subgroup.zpowers g ∧
      c < ∑ p ∈ scaledInterval a b s, placeLogWeight h p := by
  filter_upwards [generator_interval_lower hm hP hi g ha hab hc] with s hs
  by_contra! he
  exact hs.not_ge ((sum_le_sum (s := sameGenerators g)
    (fun h hh => he h (mem_filter.mp hh).2)).trans_eq (by rw [sum_const, nsmul_eq_mul]))

end FormalDerivativeRiemann.Dedekind
