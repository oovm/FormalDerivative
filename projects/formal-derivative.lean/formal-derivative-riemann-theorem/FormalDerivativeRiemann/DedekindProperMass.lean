import FormalDerivativeRiemann.DedekindProperFold

/-!
# 非单位理想的缩放权重：绝对值递推无法收缩，逐理想平方权重可和
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

/-- 从 2 开始，每个理想计一次，范数相同者保留重数。 -/
noncomputable def properMass (a : ℝ) (j : ℕ) : ℝ :=
  ‖normCount K (j+2)‖ / ((j+2 : ℕ) : ℝ)^a

theorem properMass_summable_iff (a : ℝ) : Summable (properMass K a) ↔ 1 < a := by
  have he : properMass K a = fun j : ℕ => ‖LSeries.term (normCount K) (a : ℂ) (j+2)‖ := by
    funext j
    rw [properMass, LSeries.norm_term_eq, ite_eq_right (by omega : j + 2 ≠ 0), ofReal_re]
  rw [he, summable_nat_add_iff (f := fun n => ‖LSeries.term (normCount K) (a : ℂ) n‖) 2, summable_norm_iff]
  exact (normCount_summable_iff K (s := (a : ℂ))).trans (by rw [ofReal_re])

theorem properMass_diverges {a : ℝ} (ha : a ≤ 1) :
    Tendsto (fun N => ∑ j ∈ range N, properMass K a j) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => by unfold properMass; positivity),
    properMass_summable_iff]
  exact not_lt.mpr ha

theorem properMass_no_contraction {a : ℝ} (ha : a ≤ 1) (C : ℝ) :
    ∀ᶠ N in atTop, C < ∑ j ∈ range N, properMass K a j :=
  (properMass_diverges K ha).eventually (eventually_gt_atTop C)

theorem properMass_square_iff (a : ℝ) :
    Summable (fun j : ℕ => ‖normCount K (j+2)‖ / (((j+2 : ℕ) : ℝ)^a)^2) ↔ 1/2 < a := by
  have he : (fun j : ℕ => ‖normCount K (j+2)‖ / (((j+2 : ℕ) : ℝ)^a)^2) =
      properMass K (a+a) := by
    funext j
    rw [properMass, Real.rpow_add (by positivity : (0:ℝ) < ((j+2 : ℕ) : ℝ)), sq]
  rw [he, properMass_summable_iff]
  constructor <;> intro h <;> linarith

end FormalDerivativeRiemann.Dedekind
