import FormalDerivativeRiemann.DedekindLatticeZeta

/-!
# 任意阶差分与实际 Dedekind ζ 的缩放恒等式
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open NumberField.Units

/-- 若缩放因子为零，取模即迫使实部为 1。 -/
theorem dilationFactor_zero_re {q : ℕ} (hq : 1 < q) {s : ℂ}
    (h : dilationFactor q s = 0) : s.re = 1 := by
  have hp : 0 < q := lt_trans zero_lt_one hq
  have hn : (q : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Nat.cast_ne_zero.mpr hp.ne'))
  have he := (sub_eq_zero.mp h).symm
  rw [← mul_div_assoc, mul_one, div_eq_iff hn, one_mul] at he
  have hm := congrArg (fun w : ℂ => ‖w‖) he
  simp only [Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hp] at hm
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  apply (Real.strictMono_rpow_of_base_gt_one hq').injective
  change (q : ℝ) ^ s.re = (q : ℝ) ^ (1 : ℝ)
  rw [Real.rpow_one]
  exact hm.symm

noncomputable def iteratedConeDefect (m k : ℕ) (s : ℂ) (J : (Ideal (𝓞 K))⁰) : ℂ :=
  scaleDefect (m ^ Module.finrank ℚ K) m
    ((latticeDiff K J m)^[k] (latticeZetaTerm K J s))

theorem iteratedConeDefect_eq (m : ℕ) [NeZero m] (k : ℕ) {s : ℂ} (hs : 1 < s.re)
    (J : (Ideal (𝓞 K))⁰) :
    iteratedConeDefect K m k s J =
      ((m ^ Module.finrank ℚ K : ℕ) : ℂ)^k * dilationFactor (m ^ Module.finrank ℚ K) s *
        coneSeries K J s := by
  rw [iteratedConeDefect, (lattice_scaleDefect K J m (latticeZetaTerm_hasSum K J hs).summable k).2,
    cone_scaleDefect K J m hs, mul_assoc]

noncomputable def latticeReadout (m k : ℕ) (s : ℂ) : ℂ :=
  (∑ C : ClassGroup (𝓞 K), iteratedConeDefect K m k s (inverseRep K C)) /
    (torsionOrder K : ℂ)

/-- 分母只消去单位扭群重数。右半平面内先求和再作差与先作差再求和一致。 -/
theorem latticeReadout_eq (m : ℕ) [NeZero m] (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    latticeReadout K m k s =
      ((m ^ Module.finrank ℚ K : ℕ) : ℂ)^k * dilationFactor (m ^ Module.finrank ℚ K) s *
        dedekindZeta K s := by
  unfold latticeReadout
  simp_rw [iteratedConeDefect_eq K m k hs]
  rw [← Finset.mul_sum, dedekindZeta_eq_coneSeries K hs, mul_div_assoc]

theorem lattice_multiplier_ne_zero {m : ℕ} (hm : 1 < m) (k : ℕ) {s : ℂ} (hs : s.re ≠ 1) :
    ((m ^ Module.finrank ℚ K : ℕ) : ℂ)^k * dilationFactor (m ^ Module.finrank ℚ K) s ≠ 0 := by
  have hq : 1 < m ^ Module.finrank ℚ K := one_lt_pow₀ hm Module.finrank_pos.ne'
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (lt_trans zero_lt_one hq).ne'))
    (fun h => hs (dilationFactor_zero_re hq h))

end FormalDerivativeRiemann.Dedekind
