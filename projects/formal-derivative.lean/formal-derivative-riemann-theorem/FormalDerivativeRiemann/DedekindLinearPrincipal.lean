import FormalDerivativeRiemann.DedekindLinearContinuation
import FormalDerivativeElementary.LogDerivativePrincipal

/-! Use the pole at one to rule out infinite order anywhere in the connected positive half-plane. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open FormalDerivativeElementary

variable (K : Type*) [Field K] [NumberField K]

theorem continuedZeta_positive_order {ρ : ℂ} (hp : 0 < ρ.re) (hlt : ρ.re < 1)
    (hz : continuedZeta K ρ = 0) :
    ∃ m : ℤ, 0 < m ∧ meromorphicOrderAt (continuedZeta K) ρ = m := by
  have ha := continuedZeta_analytic K ρ ⟨hp,fun h => hlt.ne (by rw [h,one_re])⟩
  have ho : 0 < meromorphicOrderAt (continuedZeta K) ρ := by
    apply (tendsto_zero_iff_meromorphicOrderAt_pos ha.meromorphicAt).mp
    simpa only [hz] using ha.continuousAt.continuousWithinAt (s := {ρ}ᶜ) |>.tendsto
  have hm : MeromorphicOn (continuedZeta K) {w : ℂ | 0 < w.re} := by
    intro w hw
    by_cases h : w = 1
    · subst w; exact continuedZeta_meromorphic_one K
    exact (continuedZeta_analytic K w ⟨hw,h⟩).meromorphicAt
  have hc : Convex ℝ {w : ℂ | 0 < w.re} := convex_halfSpace_gt reLm.isLinear 0
  have hnt : meromorphicOrderAt (continuedZeta K) ρ ≠ ⊤ := by
    apply hm.meromorphicOrderAt_ne_top_of_isPreconnected hc.isPreconnected
      (show (1:ℂ) ∈ {w : ℂ | 0 < w.re} by simp) hp
    rw [continuedZeta_simple_pole]
    decide
  generalize meromorphicOrderAt (continuedZeta K) ρ = n at *
  cases n with
  | top => exact (hnt rfl).elim
  | coe m => exact ⟨m, by exact_mod_cast ho, rfl⟩

theorem linearContinuation_zero_principal {ρ : ℂ} (hp : 1/2 < ρ.re) (hlt : ρ.re < 1)
    (hz : continuedZeta K ρ = 0) :
    ∃ m : ℤ, 0 < m ∧ meromorphicOrderAt (continuedZeta K) ρ = m ∧
      ∃ R : ℂ → ℂ, AnalyticAt ℂ R ρ ∧
        ∀ᶠ w in 𝓝[≠] ρ, linearContinuation K w = -(m:ℂ)/(w-ρ) + R w := by
  have ht : 0 < ρ.re := by linarith
  obtain ⟨m,hm,ho⟩ := continuedZeta_positive_order K ht hlt hz
  have ha := continuedZeta_analytic K ρ ⟨ht,fun h => hlt.ne (by rw [h,one_re])⟩
  exact ⟨m,hm,ho,corrected_logDeriv_principal ha.meromorphicAt ho (linearCorrection_analytic K hp)⟩

theorem linearContinuation_one_principal :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      ∀ᶠ w in 𝓝[≠] (1:ℂ), linearContinuation K w = 1/(w-1) + R w := by
  have ho : meromorphicOrderAt (continuedZeta K) 1 = ((-1:ℤ) : WithTop ℤ) := by
    rw [continuedZeta_simple_pole]; norm_num
  simpa only [linearContinuation,Int.cast_neg,Int.cast_one,neg_neg] using
    corrected_logDeriv_principal (continuedZeta_meromorphic_one K) ho
      (linearCorrection_analytic K (w := 1) (by norm_num))

end FormalDerivativeRiemann.Dedekind
