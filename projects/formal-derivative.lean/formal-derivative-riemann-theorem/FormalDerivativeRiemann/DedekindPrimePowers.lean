import FormalDerivativeRiemann.DedekindPrimeLog

/-!
# 全部素理想幂上的绝对收敛及换序
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal

theorem primePowerTerm_norm (s : ℂ) (P : PrimeIdeal K) (k : ℕ) :
    (‖primePowerTerm K s P k‖ : ℂ) = primePowerTerm K s.re P k := by
  have hp := prime_norm_gt_one K P
  have hn : absNorm P.val ≠ 0 := by omega
  have hlog : (‖Complex.log (absNorm P.val)‖ : ℂ) = Complex.log (absNorm P.val) := by
    have h := Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) (absNorm P.val))
    rw [Complex.ofReal_natCast] at h
    rw [← h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.le))]
  have hw : (‖idealTerm K s P.val‖ : ℂ) = idealTerm K s.re P.val := by
    rw [idealTerm, LSeries.norm_term_eq, ite_eq_right hn, norm_one, ofReal_div, ofReal_one,
      ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast, idealTerm, LSeries.term_of_ne_zero hn]
  rw [primePowerTerm, norm_mul, norm_pow, ofReal_mul, ofReal_pow, hlog, hw]
  rfl

/-- 先在实点求和取得非负控制，再在复点合并两个指标。 -/
theorem primePower_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun x : PrimeIdeal K × ℕ => primePowerTerm K s x.1 x.2) := by
  rw [← summable_norm_iff]
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · exact fun P => (primePowerTerm_hasSum K (s := s) (by linarith) P).summable.norm
  · apply Complex.summable_ofReal.mp
    refine (iterated_primePower_hasSum K (s := s.re) hs).summable.congr fun P => ?_
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun k => (primePowerTerm_norm K s P k).symm

theorem primePower_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun x : PrimeIdeal K × ℕ => primePowerTerm K s x.1 x.2)
      (-logDeriv (dedekindZeta K) s) := by
  have h := primePower_summable K hs
  rw [h.hasSum_iff, h.tsum_prod, (iterated_primePower_hasSum K hs).tsum_eq,
    normWeight_div_eq_neg_logDeriv K hs]

end FormalDerivativeRiemann.Dedekind
