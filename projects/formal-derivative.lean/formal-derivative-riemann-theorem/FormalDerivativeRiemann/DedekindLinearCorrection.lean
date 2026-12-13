import FormalDerivativeRiemann.DedekindCompositeMass
import FormalDerivativeRiemann.DedekindPrimeTableMoment
import FormalDerivativeRiemann.DedekindRegularZeta

/-! Separate composite norms and the missing reciprocal prime before continuing the degree-one series. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def linearCorrection (n : ℕ) : ℂ :=
  if n.Prime then normMangoldt K n / (n : ℂ) else normMangoldt K n

theorem linearCorrection_summable {w : ℂ} (hw : 1/2 < w.re) :
    LSeriesSummable (linearCorrection K) w := by
  have h1 : 1 < (w+1).re := by rw [add_re,one_re]; linarith
  have h := (continued_logDeriv_series K h1).summable.norm
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    ((compositeMass_summable K hw).add h)
  intro n
  by_cases hn : n = 0
  · simp [hn,compositeMass]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
  by_cases hp : n.Prime
  · rw [linearCorrection,ite_eq_left hp,compositeMass,ite_eq_left hp,zero_div,zero_add,
      Complex.cpow_add w 1 (by exact_mod_cast hn : (n:ℂ) ≠ 0),Complex.cpow_one,div_div,
      mul_comm ((n:ℂ)^w)]
  · rw [linearCorrection,ite_eq_right hp,compositeMass,ite_eq_right hp]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (norm_nonneg _))
    rw [norm_div,norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]

theorem linearCorrection_analytic {w : ℂ} (hw : 1/2 < w.re) :
    AnalyticAt ℂ (LSeries (linearCorrection K)) w := by
  obtain ⟨b,hb,hbw⟩ := exists_between hw
  have hs := linearCorrection_summable K (w := (b:ℂ)) hb
  exact LSeries_analyticOnNhd _ w (hs.abscissaOfAbsConv_le.trans_lt (by simpa using hbw))

end FormalDerivativeRiemann.Dedekind
