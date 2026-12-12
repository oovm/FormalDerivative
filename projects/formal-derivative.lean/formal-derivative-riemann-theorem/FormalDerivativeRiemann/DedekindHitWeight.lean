import FormalDerivativeRiemann.DedekindMinpolyPrimes

/-!
# 命中有限整数集的全部一次素理想的统一权重界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Module Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type*} [Field K] [NumberField K]

private theorem eval_natAbs_power (P : ℤ[X]) :
    ∃ D : ℕ, ∀ H : ℕ, 2 ≤ H → ∀ k : ℤ, k.natAbs ≤ H → (P.eval k).natAbs ≤ H ^ D := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨d,hd⟩ := hP
    obtain ⟨e,he⟩ := hQ
    refine ⟨max d e + 1, fun H hH k hk => ?_⟩
    have h1 : 1 ≤ H := by omega
    rw [eval_add, pow_succ]
    calc
      _ ≤ (P.eval k).natAbs + (Q.eval k).natAbs := Int.natAbs_add_le _ _
      _ ≤ H ^ max d e + H ^ max d e := Nat.add_le_add
        ((hd H hH k hk).trans (Nat.pow_le_pow_right h1 (le_max_left _ _)))
        ((he H hH k hk).trans (Nat.pow_le_pow_right h1 (le_max_right _ _)))
      _ ≤ _ := by rw [← mul_two]; exact Nat.mul_le_mul_left _ hH
  | monomial d a =>
    refine ⟨a.natAbs + d, fun H hH k hk => ?_⟩
    rw [eval_monomial, Int.natAbs_mul, Int.natAbs_pow, pow_add]
    exact Nat.mul_le_mul (a.natAbs.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hH _))
      (Nat.pow_le_pow_left hk _)

variable (α : 𝓞 K)

noncomputable def hitWeight (S : Finset ℤ) (n : ℕ) : ℂ :=
  ∑ p ∈ hitPrimes α S n, (linearMultiplicity K p : ℂ) * Complex.log p

theorem norm_hitWeight_le (S : Finset ℤ) (n : ℕ) :
    ‖hitWeight α S n‖ ≤ (finrank ℚ K : ℝ) * ∑ p ∈ hitPrimes α S n, Real.log p := by
  unfold hitWeight
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  have h := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h.one_le)
  rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast p,
    ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.norm_real, Real.norm_of_nonneg hlog]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (linearMultiplicity_le K h)) hlog

/-- 集合和截断可以独立变化；常数只由域和所选元素确定。 -/
theorem hitWeight_bound (hα : α ∉ (algebraMap ℤ (𝓞 K)).range) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℤ) (H n : ℕ), 2 ≤ H →
      (∀ k ∈ S, k.natAbs ≤ H) → ‖hitWeight α S n‖ ≤ C * S.card * Real.log H := by
  obtain ⟨D,hD⟩ := eval_natAbs_power (minpoly ℤ α)
  refine ⟨(finrank ℚ K : ℝ) * D, by positivity, fun S H n hH hS => ?_⟩
  have hsum : (∑ k ∈ S, Real.log ((minpoly ℤ α).eval k).natAbs) ≤
      ∑ _k ∈ S, (D : ℝ) * Real.log H := by
    refine sum_le_sum fun k hk => ?_
    have hk0 := Int.natAbs_pos.mpr (minpoly_integer_value_ne_zero α hα k)
    rw [← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr hk0) (by exact_mod_cast hD H hH k (hS k hk))
  refine (norm_hitWeight_le α S n).trans ((mul_le_mul_of_nonneg_left
    ((hitPrimes_log_le α hα S n).trans hsum) (Nat.cast_nonneg (finrank ℚ K) : (0:ℝ) ≤ _)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end FormalDerivativeRiemann.Dedekind
