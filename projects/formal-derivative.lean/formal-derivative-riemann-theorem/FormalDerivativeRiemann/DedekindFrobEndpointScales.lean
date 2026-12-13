import FormalDerivativeRiemann.DedekindFrobPrimeEndpoint

/-! A right zero forces a power-sized one-sided discrepancy at prime
endpoints in every sufficiently large logarithmic scale neighborhood. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical NNReal
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K : Type*} [Field K] [NumberField K]

def endpointExcess (P : ℚ[X]) (g : P.Gal) (q α : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ Real.log q / Fintype.card P.Gal + (p:ℝ) ^ (-α) < primeEndpointSum g q p

/-- The logarithmic neighborhood may be prescribed before the threshold.
The channel and the prime are selected after the scale. -/
def frequentEndpointScales (P : ℚ[X]) (q α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop, ∃ (g : P.Gal) (p : ℕ),
    (1-δ)*T ≤ Real.log p ∧ Real.log p ≤ (1+δ)*T ∧ endpointExcess P g q α p

theorem endpoint_scales_of_run (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {z : ℂ} (hx : z.re ≤ 0)
    (h : ∀ r ∈ Set.Ioc (0:ℝ) (1/4), ∀ b : ℝ, 0 < b → positiveChannelRun K z r b)
    {q α : ℝ} (hq : 1 < q) (ha : -z.re < α) (ha' : α < 1/2) :
    frequentEndpointScales (minpoly ℚ (θ:K)) q α := by
  intro δ hδ
  obtain ⟨β,hβ,hβα⟩ := exists_between ha
  have ha0 : 0 < α := (neg_nonneg.mpr hx).trans_lt ha
  let r := min (1/4 : ℝ) (min (δ/2) (α-β))
  have hr : r ∈ Set.Ioc (0:ℝ) (1/4) :=
    ⟨lt_min (by norm_num) (lt_min (half_pos hδ) (sub_pos.mpr hβα)),min_le_left _ _⟩
  have hrδ : r ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrβ : r ≤ α-β := (min_le_right _ _).trans (min_le_right _ _)
  have hκ : r ∈ Set.Ioc (0:ℝ) (1/2) := ⟨hr.1,by linarith only [hr.2]⟩
  have hpow : β ≤ α*(1-r-r) := by
    linarith only [hrβ,mul_le_mul_of_nonneg_right ha'.le hr.1.le]
  obtain ⟨c,hc,hc'⟩ := generatorIntervalFamily_of_run θ he hd hr (Real.log_pos hq) hκ
    hx hβ (hβα.trans ha') (h _ hr _ (Real.log_pos hq))
  obtain ⟨w,C,hw,_,ht⟩ := hc' c hc le_rfl
  filter_upwards [ht,eventually_gt_atTop 0] with T hT ht0
  have hv := Real.coe_toNNReal _ (mul_pos hc ht0).le
  obtain ⟨g,hg⟩ := hT _ hv
  have hv0 : (c*T).toNNReal ≠ 0 := by
    intro heq
    rw [heq, NNReal.coe_zero] at hv
    exact (mul_pos hc ht0).ne hv
  obtain ⟨p,hp,hl,hu,hex⟩ := hg.prime_endpoint hv0 hq ht0 hw hr.2
  refine ⟨g,p,(mul_le_mul_of_nonneg_right (by linarith only [hrδ]) ht0.le).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hrδ,hδ]) ht0.le),hp,?_⟩
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) hex
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hp.pos), Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hpow ht0.le,mul_le_mul_of_nonneg_left hl ha0.le]

theorem frequentEndpointScales.fixed_group {P : ℚ[X]} {q α : ℝ}
    (h : frequentEndpointScales P q α) :
    ∃ g : P.Gal, ∃ᶠ p : ℕ in atTop, endpointExcess P g q α p := by
  apply Filter.frequently_exists.mp
  intro hbad
  obtain ⟨N,hN⟩ := eventually_atTop.1 hbad
  obtain ⟨T,ht,hT⟩ := ((h (1/2) (by norm_num)).and (eventually_ge_atTop (2*(N:ℝ)))).exists
  obtain ⟨g,p,hl,_,hp⟩ := ht
  have hlog := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hp.1.pos : 0 < (p:ℝ))
  have hnp : (N:ℝ) ≤ p := by linarith only [hT,hl,hlog]
  exact hN p (Nat.cast_le.mp hnp) ⟨g,hp⟩

def hasPrimeEndpointExcess (K : Type*) [Field K] [NumberField K] (ρ : ℂ) : Prop :=
  ∃ θ : 𝓞 K, 0 < θ.exponent ∧ (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K ∧
    ∀ q : ℝ, 1 < q → ∀ α ∈ Set.Ioo (1-ρ.re) (1/2),
      frequentEndpointScales (minpoly ℚ (θ:K)) q α

theorem prime_endpoint_excess_of_run {ρ : ℂ} (hhi : ρ.re < 1)
    (h : ∀ r ∈ Set.Ioc (0:ℝ) (1/4), ∀ b : ℝ, 0 < b → positiveChannelRun K (ρ-1) r b) :
    hasPrimeEndpointExcess K ρ := by
  obtain ⟨θ,hmon,_,hd,he⟩ := exists_primitive_polynomial K
  have hd' : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K := by
    rw [← integer_minpoly_map θ,hmon.natDegree_map,hd]
  refine ⟨θ,he,hd',?_⟩
  intro q hq α ha
  exact endpoint_scales_of_run θ he hd' (by rw [sub_re,one_re]; linarith only [hhi]) h
    hq (by rw [sub_re,one_re]; linarith only [ha.1]) ha.2

theorem prime_endpoint_excess_of_right_zero {ρ : ℂ} (hz : continuedZeta K ρ = 0)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    hasPrimeEndpointExcess K ρ ∨
    ∃ σ : ℂ, continuedZeta ℚ σ = 0 ∧ 1/2 < σ.re ∧ σ.re < 1 ∧
      hasPrimeEndpointExcess ℚ σ := by
  rcases positive_channel_dichotomy hz hlo hhi with h | ⟨w,hw,hn,h⟩
  · exact Or.inl (prime_endpoint_excess_of_run hhi h)
  have hz' := hw.2.resolve_left hn
  have hu : (w+1).re < 1 := by
    by_contra! hle
    exact continuedZeta_ne_zero_of_one_le ℚ hle (by simpa using hn) hz'
  refine Or.inr ⟨w+1,hz',?_,hu,prime_endpoint_excess_of_run hu ?_⟩
  · rw [add_re,one_re]
    linarith only [hw.1]
  · rwa [add_sub_cancel_right]

end FormalDerivativeRiemann.Dedekind
