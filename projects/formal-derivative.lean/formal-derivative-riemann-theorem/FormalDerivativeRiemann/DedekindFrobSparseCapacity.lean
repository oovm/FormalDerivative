import FormalDerivativeRiemann.DedekindFrobManyEndpoints

/-! A simultaneous upper bound on exceptional counts is needed only on
arbitrarily late logarithmic neighborhoods. Isolated exceptions are allowed. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {P : ℚ[X]} {q α γ b : ℝ}

/-- Increasing the error exponent leaves enough room for exceptional
endpoints in the same interval to be tested at their own scales. -/
theorem frequentEndpointScales.many_near (h : frequentEndpointScales P q α)
    (hq : 1 < q) (hαγ : α < γ) (hg : 0 < γ) (hb : b < 1-α)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ (g : P.Gal) (p : ℕ), p.Prime ∧
      (1-δ)*T ≤ Real.log p ∧ Real.log p ≤ (1+δ)*T ∧
      (p:ℝ)^b < (excessPrimeSet P g q γ p).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((endpointExcess.many_power (P := P) hq hb).and
    (halfExcessEndpoints_subset (P := P) hq hαγ hg))
  let r := min δ (1/2 : ℝ)
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hrδ : r ≤ δ := min_le_left _ _
  have hr2 : r ≤ 1/2 := min_le_right _ _
  filter_upwards [h r hr,eventually_ge_atTop (2*(N:ℝ))] with T ht hT
  obtain ⟨g,p,hl,hu,he⟩ := ht
  have ht0 : 0 ≤ T := le_trans (by positivity) hT
  have hlog := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr he.1.pos : 0 < (p:ℝ))
  have hnp : (N:ℝ) ≤ p := by
    linarith only [hT,hl,hlog,mul_le_mul_of_nonneg_right hr2 ht0]
  obtain ⟨hc,hs⟩ := hN p (Nat.cast_le.mp hnp)
  have hrd := mul_le_mul_of_nonneg_right hrδ ht0
  exact ⟨g,p,he.1,by linarith only [hl,hrd],by linarith only [hu,hrd],
    (hc g he).trans_le (Nat.cast_le.mpr (card_le_card (hs g)))⟩

/-- For each requested exponent a choose a slightly larger γ. The count
bound p^(1-γ) is still strictly larger than the square-root scale. -/
def sparseEndpointCapacity (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ θ : 𝓞 K, 0 < θ.exponent → (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K →
  ∀ a : ℝ, 0 < a → a < 1/2 →
    ∃ q γ δ : ℝ, 1 < q ∧ a < γ ∧ γ < 1/2 ∧ 0 < δ ∧
      ∃ᶠ T : ℝ in atTop, ∀ (g : (minpoly ℚ (θ:K)).Gal) (p : ℕ), p.Prime →
        (1-δ)*T ≤ Real.log p → Real.log p ≤ (1+δ)*T →
        ((excessPrimeSet (minpoly ℚ (θ:K)) g q γ p).card : ℝ) ≤ (p:ℝ)^(1-γ)

variable {K : Type*} [Field K] [NumberField K] {ρ : ℂ}

theorem sparseEndpointCapacity.excludes (hc : sparseEndpointCapacity K)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) : ¬ hasPrimeEndpointExcess K ρ := by
  rintro ⟨θ,he,hd,h⟩
  obtain ⟨q,γ,δ,hq,hγ,hγ',hδ,hf⟩ := hc θ he hd (1-ρ.re)
    (sub_pos.mpr hhi) (by linarith only [hlo])
  obtain ⟨α,ha,hαγ⟩ := exists_between hγ
  have hs := (h q hq α ⟨ha,hαγ.trans hγ'⟩).many_near hq hαγ
    ((sub_pos.mpr hhi).trans hγ) (sub_lt_sub_left hαγ 1) hδ
  obtain ⟨T,hupper,g,p,hp,hl,hu,hstrict⟩ := (hf.and_eventually hs).exists
  exact hstrict.not_ge (hupper g p hp hl hu)

theorem no_right_zero_of_sparse_endpoint_capacity (hc : sparseEndpointCapacity K)
    (hQ : sparseEndpointCapacity ℚ) (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    continuedZeta K ρ ≠ 0 := by
  intro hz
  rcases prime_endpoint_excess_of_right_zero hz hlo hhi with h | ⟨σ,_,hl,hu,h⟩
  · exact hc.excludes hlo hhi h
  · exact hQ.excludes hl hu h

end FormalDerivativeRiemann.Dedekind
