import FormalDerivativeRiemann.DedekindFrobGeneratorInterval
import FormalDerivativeRiemann.DedekindFrobSmoothPrimeBand

/-! A cyclic subgroup is enough to observe either root-count channel.
Average before choosing a witness, retaining the per-element normalization. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Polynomial FormalDerivativeElementary Filter Finset Topology
open scoped Classical NNReal
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1400000

section
variable {L : Type*} [Field L] [NumberField L]
local notation "G" => (L ≃ₐ[ℚ] L)

noncomputable def generatorLogWeight (g : G) (p : ℕ) : ℝ :=
  (∑ h ∈ sameGenerators g, placeLogWeight h p) / (sameGenerators g).card

theorem generatorLogWeight_mem (g : G) {p : ℕ} (hp : p.Prime) :
    generatorLogWeight g p ∈ Set.Icc 0 (Real.log p / p) := by
  refine ⟨div_nonneg (sum_nonneg fun h _ => (placeLogWeight_mem h p).1)
    (sameGenerators_pos g).le, (div_le_iff₀ (sameGenerators_pos g)).mpr ?_⟩
  exact (sum_le_sum (s := sameGenerators g) (fun h _ => placeLogWeight_le_log_div h hp)).trans_eq
    (by rw [sum_const, nsmul_eq_mul, mul_comm])

theorem generatorLogWeight_interval (hm : CosetMeans L) (g : G)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : c < (Real.log b - Real.log a) / Module.finrank ℚ L) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, c < ∑ p ∈ scaledInterval a b s, generatorLogWeight g p := by
  filter_upwards [generator_interval_of_cosets hm g ha hab hc] with s hs
  simp only [generatorLogWeight, ← sum_div]
  rw [lt_div_iff₀ (sameGenerators_pos g), mul_comm, sum_comm]
  exact hs

/-- Each original summand occurs exactly as many times as the averaging denominator. -/
private theorem generator_average (f x : G → ℝ)
    (hf : ∀ g h : G, Subgroup.zpowers g = Subgroup.zpowers h → f g = f h) :
    (∑ g : G, f g *
      ((∑ h ∈ sameGenerators g, x h) / (sameGenerators g).card)) =
      ∑ g : G, f g * x g := by
  simp only [Finset.sum_div, Finset.mul_sum]
  simp only [sameGenerators, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  let a := f h * (x h / (sameGenerators h).card)
  calc
    _ = ∑ g : G, if Subgroup.zpowers g = Subgroup.zpowers h then a else 0 := by
      refine sum_congr rfl fun g _ => ?_
      by_cases he : Subgroup.zpowers g = Subgroup.zpowers h
      · simp only [a, sameGenerators, he, hf g h he, if_true]
      · simp [he, Ne.symm he]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change ((sameGenerators h).card : ℝ) * a = _
      unfold a
      rw [mul_left_comm, mul_div_cancel₀ _ (sameGenerators_pos h).ne']

end

variable {P : ℚ[X]}

theorem channelMultiplicity_generators (m : Bool) {g h : P.Gal}
    (he : Subgroup.zpowers g = Subgroup.zpowers h) :
    channelMultiplicity P m g = channelMultiplicity P m h := by
  simp only [channelMultiplicity, permutationMultiplicity, classFixedCount_mk,
    fixedBy_same_generators (P.rootSet ℂ) he]

/-- Each original summand occurs exactly as many times as the averaging denominator. -/
theorem channel_generator_average (m : Bool) (x : P.Gal → ℝ) :
    (∑ g : P.Gal, (channelMultiplicity P m g : ℝ) *
      ((∑ h ∈ sameGenerators g, x h) / (sameGenerators g).card)) =
      ∑ g : P.Gal, (channelMultiplicity P m g : ℝ) * x g := by
  exact generator_average (L := P.SplittingField) (fun g => (channelMultiplicity P m g : ℝ)) x
    (fun _ _ he => congrArg Nat.cast (channelMultiplicity_generators m he))

noncomputable def generatorWindowExcess (P : ℚ[X]) (g : P.Gal) (v : ℝ≥0) (b Y R : ℝ) : ℝ :=
  (∑ p ∈ logBandPrimes Y R, generatorLogWeight g p *
    normalWindow v b (Real.log p - Y)) - b / Fintype.card P.Gal

theorem generatorWindowExcess_eq (g : P.Gal) (v : ℝ≥0) (b Y R : ℝ) :
    generatorWindowExcess P g v b Y R =
      (∑ h ∈ sameGenerators g, placeWindowExcess P h v b Y R) / (sameGenerators g).card := by
  simp only [generatorWindowExcess, generatorLogWeight, div_mul_eq_mul_div, sum_mul, ← sum_div,
    placeWindowExcess, movingPlaceTerm, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [sum_comm, sub_div, div_right_comm _ (Fintype.card P.Gal : ℝ),
    mul_div_cancel_left₀ _ (sameGenerators_pos g).ne']

variable {K : Type*} [Field K] [NumberField K]

theorem channelExcess_generator_reconstruct (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    (m : Bool) (v : ℝ≥0) (b Y R : ℝ)
    (hl : ∀ p ∈ logBandPrimes Y R, frobThreshold θ < p) :
    channelExcess K m v b Y R =
      ∑ g : (minpoly ℚ (θ:K)).Gal, (channelMultiplicity (minpoly ℚ (θ:K)) m g : ℝ) *
        generatorWindowExcess (minpoly ℚ (θ:K)) g v b Y R := by
  rw [channelExcess_reconstruct θ he hd m v b Y R hl]
  simp only [generatorWindowExcess_eq]
  exact (channel_generator_average m
    (fun g => placeWindowExcess (minpoly ℚ (θ:K)) g v b Y R)).symm

end FormalDerivativeRiemann.Dedekind
