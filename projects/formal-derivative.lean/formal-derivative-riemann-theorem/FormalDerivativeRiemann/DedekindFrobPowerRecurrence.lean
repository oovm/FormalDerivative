import FormalDerivativeRiemann.DedekindFrobDilationExcess

/-! Recurrence at integer powers with one exponent for all bases. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

theorem logPrimeScale_tendsto (J : ℕ) {q : ℕ} (hq : 1 < q) :
    Tendsto (fun n : ℕ => logPrimeScale (q^n) ((q^n)^J)) atTop atTop := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hb : Tendsto (fun n : ℕ => Real.log ((q^n : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_pow]
    exact Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq')
  refine tendsto_atTop_mono (fun n => ?_) hb
  have hp : 0 < q^n := pow_pos (by omega) _
  have hl := Real.log_nonneg (show (1:ℝ) ≤ (q^n : ℕ) by exact_mod_cast hp)
  unfold logPrimeScale
  rw [log_padded_power hp J 100]
  push_cast at hl ⊢
  linarith only [hl,mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hl]

/-- The exponent can be fixed before choosing any base, including the prime
that will eventually be used to represent the digits. -/
theorem recurring_dilation_excess {P : ℚ[X]} {z : ℂ} (hz : -z.re < 1/2)
    (h : recurringPlaceIntervals P z) :
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
    ∃ (g : P.Gal) (w C : ℝ), 0 < w ∧ 0 < C ∧
      ∃ᶠ n : ℕ in atTop, 2 ≤ q^n ∧ ∃ v : ℝ≥0, 1 ≤ (v:ℝ) ∧
        dilationPlaceExcess P g q (q^n) ((q^n)^J) v w C := by
  obtain ⟨β,hβ,hβ'⟩ := exists_between hz
  filter_upwards [eventually_power_margin hβ' 100,eventually_ge_atTop 1] with J hm hJ
  intro q hq
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  let κ : ℝ := 1 / (2*(J:ℝ)+100)
  have hκ : κ ∈ Set.Ioc (0:ℝ) (1/2) := by
    refine ⟨by unfold κ; positivity,?_⟩
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) J])
  have hr : κ/2 ∈ Set.Ioc (0:ℝ) (1/4) :=
    ⟨half_pos hκ.1,by linarith only [hκ.2]⟩
  obtain ⟨c,hc,hs⟩ := h _ hr _ (Real.log_pos hq') _ hκ β ⟨hβ,hβ'⟩
  obtain ⟨w,C,hw,hC,ht⟩ := hs c hc le_rfl
  let T := fun n : ℕ => logPrimeScale (q^n) ((q^n)^J)
  have hT : Tendsto T atTop atTop := logPrimeScale_tendsto J hq
  obtain ⟨g,hg⟩ := ht T hT
  refine ⟨g,w,C*102,hw,by positivity,?_⟩
  apply (hg.and_eventually ((hT.eventually (eventually_ge_atTop (1/c))).and
    (eventually_ge_atTop 1))).mono
  rintro n ⟨hn,ht',hn'⟩
  have hB : 2 ≤ q^n := by
    have hh := Nat.pow_le_pow_right (by omega : 0 < q) hn'
    exact (show 2 ≤ q^1 by rw [pow_one]; omega).trans hh
  have hv : 1 ≤ c*T n := by linarith only [(div_le_iff₀ hc).mp ht']
  have hcoe := Real.coe_toNNReal _ (zero_le_one.trans hv)
  refine ⟨hB,_,hv.trans hcoe.ge,dilationPlaceExcess_of_family hB hJ hC ?_ (hn _ hcoe)⟩
  simpa using hm

end FormalDerivativeRiemann.Dedekind
