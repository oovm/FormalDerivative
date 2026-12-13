import FormalDerivativeRiemann.DedekindFrobCosetPrime

/-! The logarithmic mean on every coset action follows from the prime
ideal theorem for its fixed field. The exceptional sum is eventually constant. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Polynomial FormalDerivativeElementary Filter Finset MulAction Topology
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1600000

section
variable (L : Type*) [Field L] [NumberField L]
local notation "G" => (L ≃ₐ[ℚ] L)

theorem coset_moment_reference [IsGalois ℚ L] (H : Subgroup G) :
    cosetMoment (placeReference L).val H = 1 := by
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  have hc : (Nat.card (G ⧸ H) : ℝ) * Nat.card H = Module.finrank ℚ L := by
    exact_mod_cast (Subgroup.card_eq_card_quotient_mul_card_subgroup H).symm.trans
      (IsGalois.card_aut_eq_finrank ℚ L)
  rw [cosetMoment_eq, subgroupMass, ← sum_filter]
  change (Nat.card (G ⧸ H) : ℝ) *
    (∑ _g ∈ univ.filter (fun g : G => g ∈ H), (1 : ℝ) / Module.finrank ℚ L) = 1
  rw [sum_const, nsmul_eq_mul]
  have hs : (univ.filter (fun g : G => g ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  rw [hs]
  change (Nat.card (G ⧸ H) : ℝ) * (Nat.card H * (1 / (Module.finrank ℚ L : ℝ))) = 1
  rw [← mul_assoc, hc, mul_one_div, div_self hd]

theorem coset_moment_sum (H : Subgroup G) (n : ℕ) :
    cosetMoment (placeThetaClass L n).val H =
      (∑ p ∈ Nat.primesLE n, cosetMoment (fun g => placePrimeMass L g p) H *
        Real.log p) / (n:ℝ) := by
  simp only [cosetMoment, placeThetaClass, ← mul_div_assoc, ← Finset.sum_div,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end

private theorem prime_mean_of_tail {f g : ℕ → ℝ}
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → f p = g p)
    (hg : Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, g p) / (n:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, f p) / (n:ℝ)) atTop (𝓝 1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let C := ∑ p ∈ Nat.primesLE N, (f p - g p)
  have hc : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := hc.add hg
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs : C = ∑ p ∈ Nat.primesLE n, (f p - g p) := by
    refine sum_subset (fun p hp => ?_) (fun p hp hpn => ?_)
    · obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨hle.trans hn,hpr⟩
    · have hpr := (Nat.mem_primesLE.mp hp).2
      have hlt : N < p := lt_of_not_ge fun hle => hpn (Nat.mem_primesLE.mpr ⟨hle,hpr⟩)
      exact sub_eq_zero.mpr (hN p hlt.le hpr)
  rw [← add_div, hs, sum_sub_distrib, sub_add_cancel]

variable {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)
  (hi : Irreducible P)
local notation "L" => P.SplittingField

include hm hP hi in
theorem splitting_coset_means : CosetMeans L := by
  let _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field hi.separable
  intro H
  simp only [coset_moment_sum, coset_moment_reference]
  apply prime_mean_of_tail (g := splitWeight (IntermediateField.fixedField H)) _
    (splitTheta_mean (IntermediateField.fixedField H))
  filter_upwards [coset_prime_eq_linear hm hP hi H] with p he hp
  rw [he hp, splitWeight]

include hm hP hi in
theorem conjugate_generator_interval_lower (g : L ≃ₐ[ℚ] L)
    (hg : ∀ h : L ≃ₐ[ℚ] L, Subgroup.zpowers h = Subgroup.zpowers g → IsConj g h)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : c < (Real.log b - Real.log a) / Module.finrank ℚ L) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, c < ∑ p ∈ scaledInterval a b s, placeLogWeight g p :=
  place_interval_lower_of_cosets L (splitting_coset_means hm hP hi) g hg ha hab hc

end FormalDerivativeRiemann.Dedekind
