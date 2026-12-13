import FormalDerivativeRiemann.DedekindFrobGeneratorBands
import FormalDerivativeRiemann.DedekindFrobRealExcess
import FormalDerivativeRiemann.DedekindFrobPowerChoice

/-! Both the fixed-interval lower bounds and the moving excess refer to
one normalized generator weight, chosen before the recurrent scales. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical NNReal
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {K : Type*} [Field K] [NumberField K]

def realSectionExcess (ω : ℕ → ℝ) (d q B m : ℕ) (U : Finset ℝ) (w : ℝ) : Prop :=
    ∃ (c : ℕ → ℝ) (f : ℕ → ℤ),
      let L := Real.log q
      let ε := 1/(m:ℝ)^20
      let D := realLiftCells (m^4) L 0 c f
      let A := realLiftCells (m^4) L ε c f
      dispersedMesh (commonPrimeSample B m) (fun p : ℕ => Real.log p) (m^4) L ε c ∧
      2*ε < L/((m^4:ℕ):ℝ)/2 ∧
      D ⊆ Set.Icc (1/(B:ℝ)) B ∧
      (∀ x : ℝ, 0 < x → ∃ k : ℤ, x*(q:ℝ)^k ∈ D) ∧
      meshLogWidth (m^4) L 0 c f = L ∧
      L - 1/(m:ℝ)^3 ≤ meshLogWidth (m^4) L ε c f ∧
      (∀ x ∈ A, ∀ y : ℝ, |y-x| ≤ 1/(m:ℝ)^100 → y ∈ interior D) ∧
      ∀ s : ℝ, inLogBand U w s → ∃ V : Finset ℕ,
        (∀ p : ℕ, p ∈ V ↔ p.Prime ∧ s/((m:ℝ)^2 * (B:ℝ)^100)*p ∈ A) ∧
        L / d + (B:ℝ)/m < ∑ p ∈ V, ω p

def generatorBandsAt (P : ℚ[X]) (g : P.Gal) (J q n : ℕ) (w C : ℝ) : Prop :=
  let B := q^n
  let m := B^J
  let d := Fintype.card P.Gal
  0 < n ∧ 1000*(J+1) ≤ B ∧ ∃ U : Finset ℝ,
    Real.log m ≤ d * (U.card:ℝ) ∧ (U.card:ℝ) ≤ C * Real.log m ∧ spacedStarts U w ∧
    (∀ u ∈ U, 0 ≤ u ∧ u+w ≤ Real.log B) ∧
    smoothPrimeBand (generatorLogWeight g) d q B m U w ∧
    trimmedPowerBand (generatorLogWeight g) d q n B m U w ∧
    realSectionExcess (generatorLogWeight g) d q B m U w

def hasRecurringGeneratorBands (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ θ : 𝓞 K, 0 < θ.exponent ∧ (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K ∧
    ∀ᶠ J : ℕ in atTop, 101 ≤ J ∧ ∀ q : ℕ, 1 < q →
    ∃ (g : (minpoly ℚ (θ:K)).Gal) (w C : ℝ), 0 < w ∧ 0 < C ∧
      (∀ p : ℕ, p.Prime → generatorLogWeight g p ∈ Set.Icc 0 (Real.log p / p)) ∧
      (∀ a b c : ℝ, 0 < a → a < b →
        c < (Real.log b - Real.log a) / Fintype.card (minpoly ℚ (θ:K)).Gal →
        ∀ᶠ s : ℝ in 𝓝[>] 0, c < ∑ p ∈ scaledInterval a b s, generatorLogWeight g p) ∧
      ∃ᶠ n : ℕ in atTop, generatorBandsAt (minpoly ℚ (θ:K)) g J q n w C

theorem recurring_generator_bands_of_run {z : ℂ} (hx : z.re ≤ 0) (hz : -z.re < 1/2)
    (h : ∀ r ∈ Set.Ioc (0:ℝ) (1/4), ∀ b : ℝ, 0 < b → positiveChannelRun K z r b) :
    hasRecurringGeneratorBands K := by
  obtain ⟨θ,hmon,_,hd,he⟩ := exists_primitive_polynomial K
  have hd' : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K := by
    rw [← integer_minpoly_map θ,hmon.natDegree_map,hd]
  let P := minpoly ℚ (θ:K)
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
  have hmeans := splitting_coset_means hmon (integer_minpoly_map θ) hi
  let _ : IsGalois ℚ P.SplittingField := IsGalois.of_separable_splitting_field hi.separable
  have hcard : Fintype.card P.Gal = Module.finrank ℚ P.SplittingField := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ P.SplittingField
  refine ⟨θ,he,hd',?_⟩
  obtain ⟨β,hβ,hβ'⟩ := exists_between hz
  filter_upwards [eventually_power_margin hβ' 100,eventually_ge_atTop 101] with J hm hJ
  refine ⟨hJ,?_⟩
  intro q hq
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  let κ : ℝ := 1 / (2*(J:ℝ)+100)
  have hκ : κ ∈ Set.Ioc (0:ℝ) (1/2) := by
    refine ⟨by unfold κ; positivity,?_⟩
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) J])
  have hr : κ/2 ∈ Set.Ioc (0:ℝ) (1/4) :=
    ⟨half_pos hκ.1,by linarith only [hκ.2]⟩
  obtain ⟨c,hc,hs⟩ := generatorIntervalFamily_of_run θ he hd' hr (Real.log_pos hq') hκ
    hx hβ hβ' (h _ hr _ (Real.log_pos hq'))
  obtain ⟨w,C,hw,hC,ht⟩ := hs c hc le_rfl
  let T := fun n : ℕ => logPrimeScale (q^n) ((q^n)^J)
  have hT : Tendsto T atTop atTop := logPrimeScale_tendsto J hq
  have hp : Tendsto (fun n : ℕ => q^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ g : P.Gal, generatorBandsAt P g J q n w (C*102) := by
    apply Eventually.frequently
    filter_upwards [hT.eventually ht,hT.eventually (eventually_ge_atTop (1/c)),
      hp.eventually (eventually_ge_atTop (1000*(J+1))),eventually_ge_atTop 1] with n ht' hv' hb hn
    have hv : 1 ≤ c*T n := by linarith only [(div_le_iff₀ hc).mp hv']
    have hcoe := Real.coe_toNNReal _ (zero_le_one.trans hv)
    obtain ⟨g,hg⟩ := ht' _ hcoe
    have hB : 2 ≤ q^n := by change 1000*(J+1) ≤ q^n at hb; omega
    obtain ⟨U,hl,hu,hsp,hbounds,hsm⟩ := generatorSmooth_of_family hB
      (show 1 ≤ J by omega) hC (by simpa using hm) hq (hv.trans hcoe.ge) hg
    have htr := hsm.to_trimmed_power hbounds (fun _ hp' => generatorLogWeight_mem g hp')
      hq hn rfl rfl hJ hb
    exact ⟨g,hn,hb,U,hl,hu,hsp,hbounds,hsm,htr,htr.real_excess hq hn rfl rfl hJ hb hbounds⟩
  obtain ⟨g,hg⟩ := Filter.frequently_exists.mp hfreq
  refine ⟨g,w,C*102,hw,by positivity,fun _ hpr => generatorLogWeight_mem g hpr,?_,hg⟩
  intro a b c' ha hab hc'
  apply generatorLogWeight_interval hmeans g ha hab
  rw [← hcard]
  exact hc'

theorem recurring_generator_bands_of_right_zero {ρ : ℂ} (hz : continuedZeta K ρ = 0)
    (hlo : 1/2 < ρ.re) (hhi : ρ.re < 1) :
    hasRecurringGeneratorBands K ∨
    ∃ σ : ℂ, continuedZeta ℚ σ = 0 ∧ 1/2 < σ.re ∧ σ.re < 1 ∧
      hasRecurringGeneratorBands ℚ := by
  rcases positive_channel_dichotomy hz hlo hhi with h | ⟨w,hw,hn,h⟩
  · exact Or.inl (recurring_generator_bands_of_run (by rw [sub_re,one_re]; linarith)
      (by rw [sub_re,one_re]; linarith) h)
  have hz' := hw.2.resolve_left hn
  have hu : (w+1).re < 1 := by
    by_contra! hle
    exact continuedZeta_ne_zero_of_one_le ℚ hle (by simpa using hn) hz'
  refine Or.inr ⟨w+1,hz',?_,hu,?_⟩
  · rw [add_re,one_re]
    linarith only [hw.1]
  · rw [add_re,one_re] at hu
    exact recurring_generator_bands_of_run (by linarith only [hu]) (by linarith only [hw.1]) h

end FormalDerivativeRiemann.Dedekind
