import FormalDerivativeRiemann.DedekindHitWeight

/-!
# 去除命中移动小集合的素数后，右侧零点仍迫使计数误差越界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Module Finset Asymptotics Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type*} [Field K] [NumberField K]

variable (α : 𝓞 K) (S : ℕ → Finset ℤ)

/-- 只留所有映射均避开指定值的素数。 -/
noncomputable def avoidingError (n : ℕ) : ℂ :=
  (∑ p ∈ Nat.primesLE n \ hitPrimes α (S n) n,
    (linearMultiplicity K p : ℂ) * Complex.log p) - n

theorem degreeOneError_avoiding (n : ℕ) :
    degreeOneError K n = avoidingError α S n + hitWeight α (S n) n := by
  rw [degreeOneError_rational_sum, avoidingError, hitWeight, sub_add_eq_add_sub,
    Finset.sum_sdiff (show hitPrimes α (S n) n ⊆ Nat.primesLE n from filter_subset _ _)]

variable (hα : α ∉ (algebraMap ℤ (𝓞 K)).range)
  (hc : ∀ n : ℕ, (S n).card ≤ Nat.sqrt n)
  (hb : ∀ n : ℕ, ∀ k ∈ S n, k.natAbs ≤ n)

include hα hc hb

theorem movingHitWeight_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ‖hitWeight α (S n) n‖ ≤ C * Real.sqrt n * Real.log n := by
  obtain ⟨C,hC,h⟩ := hitWeight_bound α hα
  refine ⟨C,hC, fun n hn => (h (S n) n n hn (hb n)).trans ?_⟩
  have h1 : 1 ≤ n := by omega
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (hc n)).trans Real.nat_sqrt_le_real_sqrt) hC)
    (Real.log_nonneg (by exact_mod_cast h1))

theorem movingHitWeight_isBigO {a : ℝ} (ha : 1/2 < a) :
    (fun n => hitWeight α (S n) n) =O[atTop] fun n : ℕ => (n : ℝ)^a := by
  obtain ⟨C,hC,h⟩ := movingHitWeight_le α S hα hc hb
  refine Asymptotics.IsBigO.of_bound (C / (a - 1/2)) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
  refine (h n hn).trans ((mul_le_mul_of_nonneg_left
    (Real.log_le_rpow_div (Nat.cast_nonneg n) (sub_pos.mpr ha)) (by positivity)).trans ?_)
  rw [Real.sqrt_eq_rpow]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (n : ℝ)^(1/2 : ℝ) * (n : ℝ)^(a - 1/2) = (n : ℝ)^a := by
    rw [← Real.rpow_add hn', add_sub_cancel]
  exact le_of_eq (by rw [← he]; ring)

theorem avoidingError_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a < ‖avoidingError α S n‖ := by
  by_contra! h
  apply degreeOneError_not_isBigO K hz hlt ha hρ
  have hrem : avoidingError α S =O[atTop] fun n : ℕ => (n : ℝ)^a := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
    exact h n hn
  exact (hrem.add (movingHitWeight_isBigO α S hα hc hb ha)).congr_left
    fun n => (degreeOneError_avoiding α S n).symm

end FormalDerivativeRiemann.Dedekind
