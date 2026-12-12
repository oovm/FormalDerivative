import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Convolution
import FormalDerivativeElementary.ArithmeticFunction.LogDerivative
import FormalDerivativeRiemann.DedekindMangoldt

/-!
# 理想计数的形式对数导数恰为按范数聚合的素理想幂权重
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal

theorem normCount_one : normCount K 1 = 1 := by
  rw [normCount_apply K one_ne_zero]
  simp [absNorm_eq_one_iff]

theorem normCount_isUnit : IsUnit (normCount K) := by
  rw [ArithmeticFunction.isUnit_iff_isUnit_apply_one, normCount_one]
  exact isUnit_one

noncomputable def normInverse : ArithmeticFunction ℂ := ↑((normCount_isUnit K).unit⁻¹)

theorem normCount_inverse : FormalDerivative.IsConvolutionInverse (normCount K) (normInverse K) :=
  ⟨(normCount_isUnit K).unit.mul_inv, (normCount_isUnit K).unit.inv_mul⟩

theorem normMangoldt_mul_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (normMangoldt K * normCount K) n) s (LSeries (normWeight K) s) := by
  have hg : LSeriesHasSum (normCount K) s (dedekindZeta K s) := by
    rw [← normCount_LSeries]
    exact ((normCount_summable_iff K).mpr hs).hasSum
  have h := ArithmeticFunction.LSeriesHasSum_mul (normMangoldt_hasSum K hs) hg
  rw [← normWeight_div_eq_neg_logDeriv K hs, div_mul_cancel₀ _ (dedekindZeta_ne_zero K hs)] at h
  exact h

/-- 绝对收敛区先乘回理想级数，再以唯一性逐项去掉解析变量。 -/
theorem normMangoldt_mul_normCount :
    normMangoldt K * normCount K = normWeight K := by
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have hf : LSeriesSummable (fun n => (normMangoldt K * normCount K) n) 2 :=
    (normMangoldt_mul_hasSum K h2).summable
  have hg := normWeight_summable K h2
  ext n
  by_cases hn : n = 0
  · simp [hn]
  refine LSeries.eq_of_LSeries_eventually_eq
    (hf.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    (hg.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) ?_ hn
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (normMangoldt_mul_hasSum K (s := x) hx).tsum_eq

theorem logDerivative_normCount :
    FormalDerivative.logDerivative (fun n => Complex.log n) (normCount K) (normInverse K) =
      normMangoldt K := by
  change normWeight K * normInverse K = _
  rw [← normMangoldt_mul_normCount, mul_assoc, (normCount_inverse K).1, mul_one]

theorem normMangoldt_divisor_sum (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, normMangoldt K x.1 * normCount K x.2 =
      Complex.log n * normCount K n := by
  rw [← ArithmeticFunction.mul_apply, normMangoldt_mul_normCount]
  rfl

end FormalDerivativeRiemann.Dedekind
