import FormalDerivativeRiemann.DedekindEndpointMass

/-! A fixed splitting field has finitely many channels. A strict gap in
the power exponent pays for all of them before the prime is selected. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [NumberField K]

variable {q a b : ℝ} {α : 𝓞 ℚ}

theorem endpointExcess_transfer (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    (ha : 0 < α.exponent) (hd' : (minpoly ℚ (α:ℚ)).natDegree = Module.finrank ℚ ℚ)
    (hq : 1 < q) (hab : a < b) :
    ∀ᶠ p : ℕ in atTop, ∀ g : (minpoly ℚ (α:ℚ)).Gal,
      endpointExcess (minpoly ℚ (α:ℚ)) g q a p →
      ∃ t : (minpoly ℚ (θ:K)).Gal, endpointExcess (minpoly ℚ (θ:K)) t q b p := by
  let P := minpoly ℚ (θ:K)
  let d : ℝ := Fintype.card P.Gal
  have hd0 : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpw := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop (q * frobThreshold θ)),
    ht.eventually (eventually_ge_atTop (q * frobThreshold α)),
    hpw.eventually (eventually_ge_atTop d)] with p hθ hα hpow
  intro g h
  obtain ⟨hp,hg⟩ := h
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hbudget : d * (p:ℝ)^(-b) ≤ (p:ℝ)^(-a) := by
    calc
      _ ≤ (p:ℝ)^(b-a) * (p:ℝ)^(-b) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by rw [← Real.rpow_add hp0, show b-a + -b = -a by ring]
  obtain ⟨hone,hs⟩ := rational_endpoint_total α ha hd' g hq hp.pos hα
  rw [hone, Nat.cast_one, div_one, hs, ← generator_endpoint_total θ he hd hq hp.pos hθ] at hg
  by_contra! hn
  have hle (t : P.Gal) : primeEndpointSum t q p ≤ Real.log q / d + (p:ℝ)^(-b) :=
    le_of_not_gt (fun hgt => hn t ⟨hp,hgt⟩)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hle t)
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  change (∑ t : P.Gal, primeEndpointSum t q p) ≤ d * (Real.log q / d + (p:ℝ)^(-b)) at hsum
  rw [mul_add, mul_div_cancel₀ _ hd0.ne'] at hsum
  exact hg.not_ge (hsum.trans (add_le_add le_rfl hbudget))

theorem frequentEndpointScales.of_rational (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    (ha : 0 < α.exponent) (hd' : (minpoly ℚ (α:ℚ)).natDegree = Module.finrank ℚ ℚ)
    (hq : 1 < q) (hab : a < b)
    (h : frequentEndpointScales (minpoly ℚ (α:ℚ)) q a) :
    frequentEndpointScales (minpoly ℚ (θ:K)) q b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (endpointExcess_transfer θ he hd ha hd' hq hab)
  intro δ hδ
  let r := min δ (1/2 : ℝ)
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hrδ : r ≤ δ := min_le_left _ _
  have hr2 : r ≤ 1/2 := min_le_right _ _
  filter_upwards [h r hr, eventually_ge_atTop (2*(N:ℝ))] with T ht hT
  obtain ⟨g,p,hl,hu,hx⟩ := ht
  have hlog := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hx.1.pos : 0 < (p:ℝ))
  have ht0 : 0 ≤ T := le_trans (by positivity) hT
  have hnp : (N:ℝ) ≤ p := by
    linarith only [hT,hl,hlog,mul_le_mul_of_nonneg_right hr2 ht0]
  obtain ⟨t,ht'⟩ := hN p (Nat.cast_le.mp hnp) g hx
  have hrd := mul_le_mul_of_nonneg_right hrδ ht0
  exact ⟨t,p,by linarith only [hl,hrd],by linarith only [hu,hrd],ht'⟩

theorem hasPrimeEndpointExcess.of_rational {ρ : ℂ} (h : hasPrimeEndpointExcess ℚ ρ)
    (K : Type*) [Field K] [NumberField K] : hasPrimeEndpointExcess K ρ := by
  obtain ⟨α,ha,hd',hx⟩ := h
  obtain ⟨θ,hm,_,hd,he⟩ := exists_primitive_polynomial K
  have hdeg : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K := by
    rw [← integer_minpoly_map θ,hm.natDegree_map,hd]
  refine ⟨θ,he,hdeg,?_⟩
  intro q hq b hb
  obtain ⟨a,ha',hab⟩ := exists_between hb.1
  exact frequentEndpointScales.of_rational θ he hdeg ha hd' hq hab
    (hx q hq a ⟨ha',hab.trans hb.2⟩)

end FormalDerivativeRiemann.Dedekind
