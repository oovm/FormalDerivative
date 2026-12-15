import FormalDerivativeRiemann.DedekindDeficitEvents

/-! A finite test. Integrate a half-open window by counting its overlap
with the candidate interval, retaining the endpoint dependence. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset MeasureTheory FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] [NumberField K]
variable {ρ : ℂ} {b β δ a : ℝ}

variable {T D L U : ℝ}

noncomputable def deficitCut (K : Type*) [Field K] [NumberField K] (b T D L U : ℝ) : ℝ :=
  (U-L)*b - ∑ p ∈ deficitPrimes b T D,
    max (min U (Real.log p + b) - max L (Real.log p)) 0 * linearLogWeight K p

theorem signedDeficit_eq_cut (K : Type*) [Field K] [NumberField K] (hb : 0 ≤ b)
    (hl : T-D ≤ L) (hlu : L ≤ U) (hu : U ≤ T+D) :
    signedDeficit K b L U = deficitCut K b T D L U := by
  let S := deficitPrimes b T D
  let I := fun p : ℕ => Set.Ioc (Real.log p) (Real.log p + b)
  let f := fun p : ℕ => (I p).indicator (fun _ => linearLogWeight K p)
  have hf (p : ℕ) (_ : p ∈ S) : Integrable (f p) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have he (X : ℝ) (hx : X ∈ Set.Ioc L U) :
      linearSharp K b X = ∑ p ∈ S, f p X := by
    have heq : linearIntervalPrimes b X = S.filter (fun p => X ∈ I p) := by
      ext p
      rw [mem_filter]
      refine ⟨fun h => ⟨deficitPrime_of_window hb ⟨hl.trans hx.1.le,hx.2.trans hu⟩ h,?_⟩,?_⟩
      · obtain ⟨_,h₁,h₂⟩ := mem_linearIntervalPrimes.mp h
        exact ⟨h₂,by linarith only [h₁]⟩
      · rintro ⟨hp,h₁,h₂⟩
        exact mem_linearIntervalPrimes.mpr ⟨(mem_logBandPrimes.mp hp).1,
          by linarith only [h₂],h₁⟩
    rw [linearSharp,heq,sum_filter]
    exact sum_congr rfl fun p _ => by simp [f, Set.indicator]
  have hi : IntervalIntegrable (linearSharp K b) volume L U :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (hl.trans (hlu.trans hu))).mpr
      (linearSharp_integrableOn K b T D)).mono_set (by
        rw [Set.uIcc_of_le hlu,Set.uIcc_of_le (hl.trans (hlu.trans hu))]
        exact Set.Icc_subset_Icc hl hu)
  rw [signedDeficit,intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le hlu,
    setIntegral_congr_fun measurableSet_Ioc he,integral_finsetSum S
      (fun p hp => (hf p hp).integrableOn),deficitCut]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  unfold f I
  rw [setIntegral_indicator measurableSet_Ioc,Set.Ioc_inter_Ioc,setIntegral_const,
    Real.volume_real_Ioc,smul_eq_mul]

theorem deficitCut_near_strip_zero (hz : continuedZeta K ρ = 0)
    (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) (hb : 0 < b)
    (hβ : 1-max ρ.re (1-ρ.re) < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ l ∈ deficitStarts b T (δ*T), ∃ u ∈ deficitEnds b T (δ*T),
      T-δ*T ≤ l ∧ l < u ∧ u ≤ T+δ*T ∧ Real.exp (-β*T) < deficitCut K b T (δ*T) l u := by
  filter_upwards [signedDeficit_near_strip_zero hz hp ht hoff hb hβ hβ' hδ] with T hT
  obtain ⟨L,U,hl,hlu,hu,hd⟩ := hT
  obtain ⟨l,h₁,u,h₂,ha,hlt,hb',h⟩ :=
    signedDeficit_events hb.le hl hlu.le hu ((Real.exp_pos _).trans hd)
  exact ⟨l,h₁,u,h₂,ha,hlt,hb',(hd.trans_le h).trans_eq
    (signedDeficit_eq_cut K hb.le ha hlt.le hb')⟩

end FormalDerivativeRiemann.Dedekind
