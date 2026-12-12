import FormalDerivativeRiemann.DedekindWindowCriterion

/-!
# 统一剔除素理想高次幂和剩余次数大于一的素理想
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

open Finset ArithmeticFunction

noncomputable def compositeMass (j : ℕ) : ℝ :=
  if j.Prime then 0 else ‖normMangoldt K j‖

theorem compositeMass_nonneg (j : ℕ) : 0 ≤ compositeMass K j := by
  unfold compositeMass
  split <;> simp

theorem compositeMass_sum_le (n : ℕ) :
    ∑ j ∈ Icc 1 n, compositeMass K j ≤
      (Module.finrank ℚ K:ℝ) * (Chebyshev.psi n - Chebyshev.theta n) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,
    show Ioc 0 n = Icc 1 n by ext j; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero],
    sum_filter,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hj : j.Prime
  · simp [compositeMass,hj]
  simpa [compositeMass,hj] using normMangoldt_le_vonMangoldt K j

theorem compositeMass_summable {b : ℝ} (hb : 1/2 < b) :
    Summable (fun j : ℕ => compositeMass K j / (j:ℝ)^b) := by
  have ho : (fun n => ∑ j ∈ Icc 1 n, compositeMass K j) =O[atTop]
      fun n : ℕ => (n:ℝ)^(1/2:ℝ) := by
    obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    refine Asymptotics.IsBigO.of_bound ((Module.finrank ℚ K:ℝ)*C) ?_
    refine Eventually.of_forall fun n => ?_
    rw [Real.norm_of_nonneg (sum_nonneg (fun j _ => compositeMass_nonneg K j)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/2:ℝ)), ← Real.sqrt_eq_rpow, mul_assoc]
    exact (compositeMass_sum_le K n).trans (mul_le_mul_of_nonneg_left (hC _) (Nat.cast_nonneg _))
  have hs := LSeriesSummable_of_sum_norm_bigO_and_nonneg (s := (b:ℂ))
    ho (compositeMass_nonneg K) (by norm_num) hb
  refine hs.norm.congr fun j => ?_
  by_cases hj : j = 0
  · simp [hj,compositeMass]
  rw [LSeries.term_of_ne_zero hj,norm_div,norm_real,
    Real.norm_of_nonneg (compositeMass_nonneg K j),norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero hj),ofReal_re]

end FormalDerivativeRiemann.Dedekind
