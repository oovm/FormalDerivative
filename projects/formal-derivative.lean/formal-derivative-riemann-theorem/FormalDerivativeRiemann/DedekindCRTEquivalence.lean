import FormalDerivativeRiemann.DedekindCRTObstruction

/-!
# 同一截断上的双素数上界与原误差界等价：CRT 本身不产生独立抵消
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem splitDiagonal_nonneg (n : ℕ) : 0 ≤ splitDiagonal K n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem centeredCRT_upper_iff {a : ℝ} (ha : 1/2 < a) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, centeredCRT K n ≤ C * ((n : ℝ)^a)^2) ↔
      degreeOneError K =O[atTop] fun n => (n : ℝ)^a := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨D,_,hD⟩ := splitDiagonal_rpow K ha
    refine Asymptotics.IsBigO.of_bound (Real.sqrt (C+D)) ?_
    filter_upwards [hC,eventually_ge_atTop (1 : ℕ)] with n hc hn
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)]
    have hsum := add_le_add hc (hD n hn)
    rw [centeredCRT_identity, ← add_mul] at hsum
    have hCD : C + D ≤ Real.sqrt (C+D)^2 := by
      rcases le_total 0 (C+D) with hp | hm
      · exact (Real.sq_sqrt hp).symm.le
      · exact hm.trans (sq_nonneg _)
    have hsq := hsum.trans (mul_le_mul_of_nonneg_right hCD (sq_nonneg _))
    rw [← mul_pow] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · intro h
    obtain ⟨C,hC⟩ := h.bound
    refine ⟨C^2,?_⟩
    filter_upwards [hC] with n hn
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^a)] at hn
    have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [← centeredCRT_identity, mul_pow] at hh
    exact le_trans (le_add_of_nonneg_right (splitDiagonal_nonneg K n)) hh

end FormalDerivativeRiemann.Dedekind
