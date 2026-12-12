import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import FormalDerivativeRiemann.DedekindPrimeSieve

/-!
# 素理想 Euler 因子的局部一致收敛与导子
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal

theorem prime_norm_gt_one (P : PrimeIdeal K) : 1 < absNorm P.val := by
  rw [Nat.one_lt_iff_ne_zero_and_ne_one]
  exact ⟨fun h => P.property.ne_zero (by simpa using absNorm_eq_zero_iff.mp h),
    fun h => P.property.not_isUnit (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp h))⟩

theorem prime_term_norm_lt_one {s : ℂ} (hs : 0 < s.re) (P : PrimeIdeal K) :
    ‖idealTerm K s P.val‖ < 1 := by
  have h := prime_norm_gt_one K P
  rw [idealTerm, LSeries.norm_term_eq, ite_eq_right (by omega : absNorm P.val ≠ 0), norm_one]
  have hp : 1 < (absNorm P.val : ℝ) ^ s.re := Real.one_lt_rpow (by exact_mod_cast h) hs
  exact (div_lt_one (by linarith)).mpr hp

noncomputable def inverseFactor (P : PrimeIdeal K) (s : ℂ) : ℂ := 1 - idealTerm K s P.val

theorem inverseFactor_ne_zero {s : ℂ} (hs : 0 < s.re) (P : PrimeIdeal K) :
    inverseFactor K P s ≠ 0 := by
  intro hz
  have h := prime_term_norm_lt_one K hs P
  rw [← sub_eq_zero.mp hz, norm_one] at h
  exact lt_irrefl _ h

theorem idealTerm_hasDerivAt (s : ℂ) (J : Ideal (𝓞 K)) :
    HasDerivAt (fun z => idealTerm K z J) (-(Complex.log (absNorm J) * idealTerm K s J)) s := by
  have h := LSeries.hasDerivAt_term (fun _ => 1) (absNorm J) s
  by_cases hn : absNorm J = 0
  · simpa only [idealTerm, hn, LSeries.term_zero, mul_zero] using h
  simpa only [idealTerm, LSeries.term_of_ne_zero hn, LSeries.logMul, mul_div_assoc] using h

theorem inverseFactor_hasDerivAt (P : PrimeIdeal K) (s : ℂ) :
    HasDerivAt (inverseFactor K P) (Complex.log (absNorm P.val) * idealTerm K s P.val) s := by
  have hd := (idealTerm_hasDerivAt K s P.val).const_sub 1
  rw [neg_neg] at hd
  exact hd

/-- 以直线 Re z = a 上的理想级数控制右侧全部素理想因子。 -/
theorem inverseFactor_locally_uniform {a : ℝ} (ha : 1 < a) :
    HasProdLocallyUniformlyOn (inverseFactor K)
      (fun z => ∏' P, inverseFactor K P z) {z : ℂ | a < z.re} := by
  have hu := (idealTerm_summable K (s := a) ha).norm.subtype (fun J => Prime J)
  have h := Summable.hasProdLocallyUniformlyOn_one_add
    (f := fun (P : PrimeIdeal K) (z : ℂ) => -idealTerm K z P.val)
    (K := {z : ℂ | a < z.re}) (isOpen_lt continuous_const continuous_re) hu
    (Eventually.of_forall fun P z hz => by
      rw [norm_neg]
      exact LSeries.norm_term_le_of_re_le_re (fun _ => 1)
        (s := a) (s' := z) (le_of_lt hz) (absNorm P.val))
    (fun P z _ => (idealTerm_hasDerivAt K z P.val).continuousAt.neg.continuousWithinAt)
  simpa only [inverseFactor, sub_eq_add_neg] using! h

end FormalDerivativeRiemann.Dedekind
