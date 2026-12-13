import FormalDerivativeRiemann.DedekindFrobFixedHeight

/-! Put both truncations on exactly the same translated log band, variance, automorphism and scale. -/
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

universe u
variable {L : Type u} [Field L] [NumberField L]

open scoped Real

theorem movingPlace_finite_comparison (g : L ≃ₐ[ℚ] L) {r b σ : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hs : 0 < σ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ᶠ H : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      ∀ (v : ℝ≥0) (u R : ℝ), (v:ℝ) = c*T → |u| ≤ T → r*T ≤ R →
        ‖((∑ p ∈ logBandPrimes (T-u) R, movingPlaceTerm g v b (T-u) p : ℝ) : ℂ) -
          placeFiniteLine g v b σ (T-u) H‖ ≤ 2 * Real.exp (-T) := by
  obtain ⟨c₀,hc₀,hcut⟩ := movingPlace_uniform_cut.{u} hr hb
  refine ⟨c₀,hc₀,?_⟩
  intro c hc hcc
  filter_upwards [movingPlace_fixed_height g hb hs hc] with H hH
  filter_upwards [hH, hcut, eventually_ge_atTop (1/c)] with T hline hprime ht
  intro v u R hv hu hR
  have hv' : 1 ≤ (v:ℝ) := by rw [hv,mul_comm]; exact (div_le_iff₀ hc).mp ht
  have hv'' : (v:ℝ) ≤ c₀*T := hv.trans_le (mul_le_mul_of_nonneg_right hcc ((abs_nonneg u).trans hu))
  have h := hprime L g v u R hv' hv'' hu hR
  rw [cutPlaceTerm_finite] at h
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((∑' p : ℕ, movingPlaceTerm g v b (T-u) p : ℝ) : ℂ) _).trans
      (add_le_add ?_ (hline v u hv hu))
  rw [norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

end FormalDerivativeRiemann.Dedekind
