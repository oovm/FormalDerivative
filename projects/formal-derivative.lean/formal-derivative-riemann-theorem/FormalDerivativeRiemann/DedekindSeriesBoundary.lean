import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.Meromorphic.Order
import FormalDerivative.ArithmeticFunction.ConvolutionDerivation
import Mathlib.Tactic

/-!
# 任意数域的原始范数级数在临界带内不能作为解析延拓
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


/-- 在正次数按理想范数分组，零次按算术函数环的约定取零。 -/
noncomputable def normCount : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)
  map_zero' := by simp

theorem normCount_apply {n : ℕ} (hn : n ≠ 0) :
    normCount K n = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) :=
  ite_eq_right hn

theorem normCount_LSeries : LSeries (normCount K) = dedekindZeta K :=
  funext (LSeries_congr (fun {_} hn => normCount_apply K hn))

theorem normCount_not_summable {s : ℂ} (hs : s.re ≤ 1) :
    ¬ LSeriesSummable (normCount K) s := by
  intro h
  let B := ∑' n, ‖LSeries.term (normCount K) s n‖
  have ht (x : ℝ) (hx : 1 < x) : ‖dedekindZeta K x‖ ≤ B := by
    rw [← normCount_LSeries]
    have hle : s.re ≤ (x : ℂ).re := hs.trans hx.le
    have h' : Summable (LSeries.term (normCount K) x) := h.of_re_le_re hle
    have h0 : Summable (LSeries.term (normCount K) s) := h
    exact (norm_tsum_le_tsum_norm h'.norm).trans (h'.norm.tsum_le_tsum
      (LSeries.norm_term_le_of_re_le_re _ hle) h0.norm)
  have hl : Tendsto (fun x : ℝ => (x-1) * dedekindZeta K x) (𝓝[>] 1) (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => ‖x-1‖ * B) (𝓝[>] 1) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => ‖x-1‖ * B) := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [norm_mul, show (x : ℂ) - 1 = ((x-1 : ℝ) : ℂ) by simp, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (ht x hx) (norm_nonneg _)
  have he := tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) hl
  exact dedekindZeta_residue_ne_zero K (Complex.ofReal_eq_zero.mp he)

/-- mathlib 此版本用不可和时取零的 tsum 定义；这里的零值不是解析零点。 -/
theorem raw_zeta_zero_of_re_le_one {s : ℂ} (hs : s.re ≤ 1) : dedekindZeta K s = 0 := by
  rw [← normCount_LSeries]
  exact LSeries.eq_zero_of_not_LSeriesSummable _ _ (normCount_not_summable K hs)

end FormalDerivativeRiemann.Dedekind
