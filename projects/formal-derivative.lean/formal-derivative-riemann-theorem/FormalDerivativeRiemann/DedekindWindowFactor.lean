import FormalDerivativeRiemann.DedekindScaleWindow

/-! The window factor does not erase any right-hand pole. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def windowFactor (s : ℂ) : ℂ :=
  ((2:ℂ)^(s+1) - 1) / (s+1)

theorem windowFactor_regular {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ windowFactor s ∧ windowFactor s ≠ 0 := by
  have hn : s+1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hp : (2:ℂ)^(s+1) ≠ 1 := by
    have h : 1 < ‖((↑(2:ℝ)):ℂ)^(s+1)‖ := by
      rw [norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2)]
      exact Real.one_lt_rpow (by norm_num) (by simp; linarith)
    intro he
    norm_num [he] at h
  refine ⟨?_,div_ne_zero (sub_ne_zero.mpr hp) hn⟩
  have he : (fun z : ℂ => (2:ℂ)^(z+1)) = fun z => Complex.exp (Complex.log 2 * (z+1)) :=
    funext fun _ => cpow_def_of_ne_zero (by norm_num) _
  have add : AnalyticAt ℂ (fun z : ℂ => z+1) s := analyticAt_id.add analyticAt_const
  have num : AnalyticAt ℂ (fun z : ℂ => (2:ℂ)^(z+1)) s := by
    rw [he]
    exact (analyticAt_const.mul add).cexp
  have h1 : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) s := analyticAt_const
  exact (num.sub h1).div add hn

theorem bilinearStep_converges {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (bilinearStep K) (-s) := by
  have h₂ : MellinConvergent (fun t => inverseStep K (t ^ (1/2:ℝ))) (-s) := by
    rw [MellinConvergent.comp_rpow (by norm_num : (1/2:ℝ) ≠ 0),
      show -s / ((↑(1/2:ℝ)) : ℂ) = -(2*s) by push_cast; ring]
    exact inverseStep_converges K (by simp; linarith)
  rw [funext (bilinearStep_eq K)]
  exact (hasMellin_sub (h₂.const_smul (2:ℂ)) (inverseStep_converges K hs)).1

theorem bilinearWindow_transform {s : ℂ} (hs : 1 < s.re) :
    HasMellin (scaleWindow (bilinearStep K)) (-s)
      (windowFactor s * mellin (bilinearStep K) (-s)) :=
  scaleWindow_mellin (f := bilinearStep K) (by unfold bilinearStep; exact
    (measurable_of_countable (inverseBilinear K)).comp (by fun_prop : Measurable (fun x : ℝ => ⌊x⌋₊)))
    hs (bilinearStep_converges K hs)

end FormalDerivativeRiemann.Dedekind
