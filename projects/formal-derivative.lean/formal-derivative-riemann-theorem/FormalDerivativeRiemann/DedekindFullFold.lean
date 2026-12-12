import FormalDerivativeRiemann.DedekindHeatPairs

/-!
# 将中心化对数导数乘回理想级数：完整卷积消去了带内极点
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def fullFold : ℕ → ℂ :=
  LSeries.convolution (primeDeviation K) (normCount K)

theorem fullFold_eq (n : ℕ) :
    fullFold K n = Complex.log n * normCount K n -
      ∑ x ∈ n.divisorsAntidiagonal, normCount K x.2 := by
  rw [fullFold, LSeries.convolution_def, ← normMangoldt_divisor_sum K n, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by simp [primeDeviation, sub_mul]

theorem fullFold_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fullFold K) s :=
  (primeDeviation_summable K hs).convolution ((normCount_summable_iff K).mpr hs)

noncomputable def foldedContinuation (s : ℂ) : ℂ :=
  -deriv (continuedZeta K) s - riemannZeta s * continuedZeta K s

theorem fullFold_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (fullFold K) s = foldedContinuation K s := by
  have hn : continuedZeta K s ≠ 0 := by
    rw [continuedZeta_eq_series K hs]
    exact dedekindZeta_ne_zero K hs
  rw [fullFold, LSeries_convolution' (primeDeviation_summable K hs)
    ((normCount_summable_iff K).mpr hs), normCount_LSeries, ← continuedZeta_eq_series K hs,
    primeDeviation_series K hs, sub_mul, logDeriv_apply, neg_mul, div_mul_cancel₀ _ hn]
  rfl

theorem foldedContinuation_analytic :
    AnalyticOnNhd ℂ (foldedContinuation K) {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  intro s hs
  have h := continuedZeta_analytic K s hs
  exact h.deriv.neg.sub ((analyticOn_riemannZeta s hs.2).mul h)

theorem fullFold_at_zero {ρ : ℂ} (hp : 0 < ρ.re) (hlt : ρ.re < 1)
    (hz : continuedZeta K ρ = 0) :
    AnalyticAt ℂ (foldedContinuation K) ρ ∧
      foldedContinuation K ρ = -deriv (continuedZeta K) ρ := by
  have hn : ρ ≠ 1 := by rintro rfl; simp at hlt
  exact ⟨foldedContinuation_analytic K ρ ⟨hp,hn⟩, by simp [foldedContinuation, hz]⟩

end FormalDerivativeRiemann.Dedekind
