import FormalDerivativeRiemann.DedekindMangoldtInterval

/-! Compare integrated shortfalls of the full logarithmic derivative and
its degree-one part. The cost is bounded on the entire right half-line,
without paying the width of the averaging interval. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem normInterval_integrableOn (w : ℕ → ℝ) (b L U : ℝ) :
    IntegrableOn (fun X => ∑ n ∈ normInterval b X, w n) (Set.Icc L U) := by
  let S := Icc 1 ⌊Real.exp U⌋₊
  let I := fun n : ℕ => Set.Ioc (Real.log n) (Real.log n + b)
  let f := fun n => (I n).indicator (fun _ => w n)
  have hf (n : ℕ) (_ : n ∈ S) : Integrable (f n) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  refine (integrable_finsetSum S hf).integrableOn.congr_fun ?_ measurableSet_Icc
  intro X hX
  have he : S.filter (fun n => X ∈ I n) = normInterval b X := by
    ext n
    rw [mem_filter,mem_normInterval]
    simp only [S,mem_Icc,I,Set.mem_Ioc]
    refine ⟨fun h => ⟨h.1.1,by linarith only [h.2.2],h.2.1⟩,?_⟩
    rintro ⟨hn,hl,hu⟩
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hnu := (Real.log_lt_iff_lt_exp hp).mp (hu.trans_le hX.2)
    exact ⟨⟨hn,Nat.le_floor hnu.le⟩,hu,by linarith⟩
  change (∑ n ∈ S, f n X) = ∑ n ∈ normInterval b X, w n
  rw [← he,sum_filter]
  exact sum_congr rfl fun n _ => by simp [f,Set.indicator]

variable (K : Type*) [Field K] [NumberField K]

noncomputable def mangoldtDeficit (b T D : ℝ) : ℝ :=
  ∫ X in Set.Icc (T-D) (T+D), max (b - mangoldtSum K b X) 0

theorem mangoldt_deficit_integrable (b T D : ℝ) :
    IntegrableOn (fun X => max (b - mangoldtSum K b X) 0) (Set.Icc (T-D) (T+D)) := by
  have hc : IntegrableOn (fun _ : ℝ => b) (Set.Icc (T-D) (T+D)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hsub : IntegrableOn (fun X => b - mangoldtSum K b X) (Set.Icc (T-D) (T+D)) :=
    hc.sub (normInterval_integrableOn (fun n => ‖normMangoldt K n‖ / n) b _ _)
  exact Integrable.pos_part hsub

theorem mangoldt_deficit_compare :
    ∃ C : ℝ, 0 < C ∧ ∀ b T D : ℝ,
      mangoldtDeficit K b T D ≤ degreeOneDeficit K b T D ∧
      degreeOneDeficit K b T D ≤ mangoldtDeficit K b T D + C * Real.exp (b-(T-D)/2) := by
  obtain ⟨C,hC,hcomp⟩ := mangoldtSum_sqrt_error K
  refine ⟨2*C,by positivity,fun b T D => ?_⟩
  let J := Set.Icc (T-D) (T+D)
  let f := fun X => max (b - mangoldtSum K b X) 0
  let g := fun X : ℝ => C * Real.exp b * Real.exp ((-1/2)*X)
  have hf : IntegrableOn f J := mangoldt_deficit_integrable K b T D
  have hu := degreeOne_deficit_integrable K b T D
  constructor
  · exact setIntegral_mono_on hf hu measurableSet_Icc (fun X _ =>
      max_le_max (sub_le_sub_left (sub_nonneg.mp (hcomp b X).1) b) le_rfl)
  have ha : (-1/2:ℝ) < 0 := by norm_num
  have hg : IntegrableOn g (Set.Ioi (T-D)) :=
    (integrableOn_exp_mul_Ioi ha _).const_mul _
  have hg' : IntegrableOn g J := by
    have hcont : Continuous g := by unfold g; fun_prop
    exact hcont.integrableOn_Icc
  have htail : (∫ X in J, g X) ≤ 2*C * Real.exp (b-(T-D)/2) := by
    unfold J
    rw [integral_Icc_eq_integral_Ioc]
    refine (setIntegral_mono_set (s := Set.Ioc (T-D) (T+D)) hg
      (Filter.Eventually.of_forall fun X => ?_) (Filter.Eventually.of_forall fun X hx => hx.1)).trans_eq ?_
    · exact mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (Real.exp_pos _).le
    · unfold g
      rw [integral_const_mul,integral_exp_mul_Ioi ha,
        show b-(T-D)/2 = b+(-1/2)*(T-D) by ring, Real.exp_add]
      ring
  calc
    _ ≤ ∫ X in J, f X + g X := by
      refine setIntegral_mono_on hu (hf.add hg') measurableSet_Icc fun X _ => ?_
      have hgX : g X = C * Real.exp (b-X/2) := by
        unfold g
        rw [mul_assoc,← Real.exp_add,show b+(-1/2)*X = b-X/2 by ring]
      change max _ 0 ≤ f X + g X
      rw [hgX]
      refine max_le ?_ (add_nonneg (le_max_right _ _) (mul_nonneg hC.le (Real.exp_pos _).le))
      have hle : b - mangoldtSum K b X ≤ f X := le_max_left _ _
      linarith only [hle,(hcomp b X).2]
    _ ≤ _ := by
      rw [integral_add hf hg']
      exact add_le_add le_rfl htail

end FormalDerivativeRiemann.Dedekind
