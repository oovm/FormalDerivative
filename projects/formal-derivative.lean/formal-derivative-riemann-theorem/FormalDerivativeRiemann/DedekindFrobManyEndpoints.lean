import FormalDerivativeRiemann.DedekindFrobEndpointCount

/-! Count each supporting prime against its own power threshold.
The zero controls the count exponent and the threshold exponent separately. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {P : ℚ[X]} {q α γ b : ℝ}

/-- Normalize the error at the new endpoint, uniformly over the entire interval. -/
theorem endpoint_power_transfer (hq : 1 < q) (hαγ : α < γ) (hg : 0 < γ) :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, k.Prime → (p:ℝ) < q*k →
      (k:ℝ)^(-γ) ≤ (p:ℝ)^(-α)/2 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop
    ((Real.log 2 + γ * Real.log q) / (γ-α))),eventually_ge_atTop 1] with p hp hp1
  intro k hk hpk
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp1
  have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr hk.pos
  have hq0 := zero_lt_one.trans hq
  have hlog := Real.log_le_log hp0 hpk.le
  rw [Real.log_mul hq0.ne' hk0.ne'] at hlog
  change _ ≤ Real.log (p:ℝ) at hp
  rw [Real.rpow_def_of_pos hk0,Real.rpow_def_of_pos hp0,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  conv_lhs => rhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [(div_le_iff₀ (sub_pos.mpr hαγ)).mp hp,mul_le_mul_of_nonneg_left hlog hg.le]

/-- An endpoint counts only when its own prime has positive weight in the same group. -/
noncomputable def excessPrimeSet (P : ℚ[X]) (g : P.Gal) (q γ : ℝ) (p : ℕ) : Finset ℕ :=
  (scaledInterval 1 q (q / (p:ℝ))).filter fun k =>
    endpointExcess P g q γ k ∧ 0 < generatorLogWeight g k

theorem halfExcessEndpoints_subset (hq : 1 < q) (hαγ : α < γ) (hg : 0 < γ) :
    ∀ᶠ p : ℕ in atTop, ∀ g : P.Gal,
      halfExcessEndpoints P g q α p ⊆ excessPrimeSet P g q γ p := by
  filter_upwards [endpoint_power_transfer hq hαγ hg,eventually_ge_atTop 1] with p ht hp
  intro g k hk
  obtain ⟨hpr,hl,hu,hx,hw⟩ := mem_supportingEndpoints hq hp hk
  exact mem_filter.mpr ⟨(mem_primeEndpoint hq hp).mpr ⟨hl,hu⟩,
    ⟨hpr,lt_of_le_of_lt (add_le_add le_rfl (ht k hpr hl)) hx⟩,hw⟩

/-- After fixing one group, arbitrarily late windows have many distinct
exceptional primes. The original endpoint still witnesses the stronger threshold. -/
theorem frequentEndpointScales.many_fixed_group (h : frequentEndpointScales P q α)
    (hq : 1 < q) (hαγ : α < γ) (hg : 0 < γ) (hb : b < 1-α) :
    ∃ g : P.Gal, ∃ᶠ p : ℕ in atTop, endpointExcess P g q α p ∧
      (p:ℝ)^b < (excessPrimeSet P g q γ p).card := by
  obtain ⟨g,hg'⟩ := h.fixed_group
  refine ⟨g,?_⟩
  apply (hg'.and_eventually ((endpointExcess.many_power (P := P) hq hb).and
    (halfExcessEndpoints_subset (P := P) hq hαγ hg))).mono
  rintro p ⟨he,hcount,hsub⟩
  exact ⟨he,(hcount g he).trans_le (Nat.cast_le.mpr (card_le_card (hsub g)))⟩

variable {K : Type*} [Field K] [NumberField K] {ρ : ℂ}

def hasManyPrimeEndpoints (K : Type*) [Field K] [NumberField K] (ρ : ℂ) : Prop :=
  ∃ θ : 𝓞 K, 0 < θ.exponent ∧ (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K ∧
    ∀ q : ℝ, 1 < q → ∀ γ ∈ Set.Ioo (1-ρ.re) (1/2), ∀ b ∈ Set.Ioo (1/2) ρ.re,
      ∃ g : (minpoly ℚ (θ:K)).Gal, ∃ᶠ p : ℕ in atTop, p.Prime ∧
        (p:ℝ)^b < (excessPrimeSet (minpoly ℚ (θ:K)) g q γ p).card

theorem hasPrimeEndpointExcess.many (h : hasPrimeEndpointExcess K ρ)
    (hhi : ρ.re < 1) : hasManyPrimeEndpoints K ρ := by
  obtain ⟨θ,he,hd,hθ⟩ := h
  refine ⟨θ,he,hd,?_⟩
  intro q hq γ hγ b hb
  obtain ⟨α,ha,ha'⟩ := exists_between (lt_min hγ.1 (sub_lt_sub_left hb.2 1))
  have hαγ := ha'.trans_le (min_le_left _ _)
  have hαb := ha'.trans_le (min_le_right _ _)
  obtain ⟨g,hg⟩ := (hθ q hq α ⟨ha,hαγ.trans hγ.2⟩).many_fixed_group hq hαγ
    ((sub_pos.mpr hhi).trans hγ.1) (show b < 1-α by linarith only [hαb])
  exact ⟨g,hg.mono fun _ hp => ⟨hp.1.1,hp.2⟩⟩

theorem many_prime_endpoints_of_right_zero (hz : continuedZeta K ρ = 0)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    hasManyPrimeEndpoints K ρ ∨
    ∃ σ : ℂ, continuedZeta ℚ σ = 0 ∧ 1/2 < σ.re ∧ σ.re < 1 ∧
      hasManyPrimeEndpoints ℚ σ := by
  rcases prime_endpoint_excess_of_right_zero hz hlo hhi with h | ⟨σ,hs,hl,hu,h⟩
  · exact Or.inl (h.many hhi)
  · exact Or.inr ⟨σ,hs,hl,hu,h.many hu⟩

end FormalDerivativeRiemann.Dedekind
