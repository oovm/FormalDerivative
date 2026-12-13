import FormalDerivativeRiemann.DedekindMellinReflection
import FormalDerivativeRiemann.RationalNormCount

/-! The rational ideal count tests the weight and normalization against a genuine theta kernel. -/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology NumberField NumberField.InfinitePlace HurwitzZeta
set_option autoImplicit false

theorem rational_completion_factor (s : ℂ) : completionFactor ℚ s = Gammaℝ s := by
  have hr : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  simp [completionFactor, discr_rat, nrRealPlaces_eq_one_of_finrank_eq_one hr,
    nrComplexPlaces_eq_zero_of_finrank_eq_one hr]

theorem rational_theta_matches : matchesIdealSeries ℚ (hurwitzEvenFEPair 0) 2 := by
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h : 1 < (x : ℂ).re := lt_trans (by norm_num : (1 : ℝ) < 2) hx
  have hn : (x : ℂ) ≠ 0 := fun he => by rw [he,zero_re] at h; norm_num at h
  have harg : ((hurwitzEvenFEPair 0).k : ℂ) * (x : ℂ) = x / 2 := by
    change (((1 / 2 : ℝ) : ℂ) * (x : ℂ)) = _
    push_cast
    ring
  have hk : (hurwitzEvenFEPair 0).k < ((x : ℂ) / 2).re := by
    change 1 / 2 < ((x : ℂ) / 2).re
    rw [div_ofNat_re]
    linarith
  rw [harg, ((hurwitzEvenFEPair 0).hasMellin hk).2, rational_completion_factor,
    rational_series h, riemannZeta_def_of_ne_zero hn,
    mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans h))]
  change _ = 2 * ((hurwitzEvenFEPair 0).Λ ((x : ℂ) / 2) / 2)
  ring

theorem rational_ideal_reflection {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) :
    continuedZeta ℚ (1 - s) = 0 ↔ continuedZeta ℚ s = 0 :=
  rational_theta_matches.zero_iff two_ne_zero hurwitzEvenFEPair_zero_symm rfl hs ht

end FormalDerivativeRiemann.Dedekind
