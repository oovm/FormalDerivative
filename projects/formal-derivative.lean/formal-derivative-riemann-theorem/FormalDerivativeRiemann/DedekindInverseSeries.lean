import FormalDerivativeRiemann.DedekindInverseBound

/-!
# 卷积逆的绝对收敛与实际 Dedekind ζ 的乘积
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem normInverse_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normInverse K) s := by
  have h : Summable (LSeries.term (normCount K) s) := (normCount_summable_iff K).mpr hs
  refine Summable.of_norm_bounded h.norm fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div]
  exact div_le_div_of_nonneg_right (normInverse_le_normCount K n) (norm_nonneg _)

theorem normInverse_mul_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (normInverse K) s * continuedZeta K s = 1 := by
  have he : (⇑(1 : ArithmeticFunction ℂ)) = LSeries.delta := by
    funext n
    by_cases hn : n = 1 <;> simp [LSeries.delta,hn]
  rw [continuedZeta_eq_series K hs,← normCount_LSeries,
    ← ArithmeticFunction.LSeries_mul' (normInverse_summable K hs) ((normCount_summable_iff K).mpr hs),
    (normCount_inverse K).2,he,LSeries_delta]
  rfl

theorem normInverse_eq_reciprocal {s : ℂ} (hs : 1 < s.re) :
    LSeries (normInverse K) s = (continuedZeta K s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (normInverse_mul_zeta K hs)

end FormalDerivativeRiemann.Dedekind
