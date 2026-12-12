import FormalDerivativeRiemann.DedekindProperObstruction
import FormalDerivativeRiemann.DedekindMultiplicityGrowth

/-!
# 相同范数先合并再平方：包括不同理想在相同缩放上的全部交叉项
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset ArithmeticFunction NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem normCount_le_sq (n : ℕ) : ‖normCount K n‖ ≤ ‖normCount K n‖ ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [normCount_apply K hn, Complex.norm_natCast]
  have h (m : ℕ) : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    by_cases hm : m = 0
    · simp [hm]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    nlinarith
  exact h _

theorem groupedMass_square_summable {a : ℝ} (ha : 1/2 < a) :
    Summable (fun j => (properMass K a j)^2) := by
  let ε := a - 1/2
  let b := a + 1/2
  have hε : 0 < ε := sub_pos.mpr ha
  have hb : 1 < b := by unfold b; linarith
  obtain ⟨C,_,hC⟩ := normCount_rpow_bound K hε
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
    (((properMass_summable_iff K b).mpr hb).mul_left C)
  let n := j + 2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by unfold n; omega)
  have he : ((n : ℝ)^a)^2 = (n : ℝ)^b * (n : ℝ)^ε := by
    rw [sq, ← Real.rpow_add hn, ← Real.rpow_add hn, show a+a = b+ε by unfold b ε; ring]
  change (‖normCount K n‖ / (n : ℝ)^a)^2 ≤ C * (‖normCount K n‖ / (n : ℝ)^b)
  rw [div_pow, he]
  calc
    _ ≤ (‖normCount K n‖ * (C * (n : ℝ)^ε)) / ((n : ℝ)^b * (n : ℝ)^ε) :=
      div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
        (by positivity)
    _ = _ := by
      rw [← mul_assoc, mul_div_mul_right _ _ (by positivity : (n : ℝ)^ε ≠ 0),
        mul_comm _ C, mul_div_assoc]

theorem groupedMass_square_iff (a : ℝ) :
    Summable (fun j => (properMass K a j)^2) ↔ 1/2 < a := by
  refine ⟨fun h => (properMass_square_iff K a).mp ?_, groupedMass_square_summable K⟩
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) h
  rw [properMass, div_pow]
  exact div_le_div_of_nonneg_right (normCount_le_sq K _) (sq_nonneg _)

theorem groupedMass_square_diverges {a : ℝ} (ha : a ≤ 1/2) :
    Tendsto (fun N => ∑ j ∈ range N, (properMass K a j)^2) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => sq_nonneg (properMass K a j)),
    groupedMass_square_iff]
  exact not_lt.mpr ha

end FormalDerivativeRiemann.Dedekind
