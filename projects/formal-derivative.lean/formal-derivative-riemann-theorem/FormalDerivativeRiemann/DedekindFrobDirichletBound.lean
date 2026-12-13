import FormalDerivativeRiemann.DedekindFrobFiniteCut

/-! The place weights have an absolutely convergent Laplace series throughout the open right half-plane. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

variable {L : Type*} [Field L] [NumberField L]

theorem placeLogWeight_le (g : L ≃ₐ[ℚ] L) {p : ℕ} (hp : p.Prime) :
    placeLogWeight g p ≤ Real.log p / (p:ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have ht : 0 < (p:ℝ) := zero_lt_one.trans_le h
  have hm : placePrimeMass L g p ≤ 1 := by
    unfold placePrimeMass
    rw [dite_eq_left hp]
    exact (rationalPlaceMass_mem p g).2
  unfold placeLogWeight
  rw [div_le_iff₀ (sq_pos_of_pos ht),sq,← mul_assoc,div_mul_cancel₀ _ ht.ne']
  exact mul_le_mul (mul_le_of_le_one_left (Real.log_nonneg h) hm)
    (sub_le_self _ zero_le_one) (sub_nonneg.mpr h) (Real.log_nonneg h)

theorem placeLogWeight_summable (g : L ≃ₐ[ℚ] L) {σ : ℝ} (hs : 0 < σ) :
    Summable fun p : ℕ => placeLogWeight g p * Real.exp (-σ * Real.log p) := by
  let a := σ / 2
  have ha : 0 < a := half_pos hs
  have hx : 1 < 1+a := by linarith
  refine Summable.of_nonneg_of_le
    (fun p => mul_nonneg (placeLogWeight_mem g p).1 (Real.exp_pos _).le) ?_
    (((Real.summable_one_div_nat_rpow).mpr hx).mul_left (1/a))
  intro p
  by_cases hp : p.Prime
  · have ht : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    have hl : Real.log p ≤ Real.exp (a * Real.log p) / a := by
      rw [le_div_iff₀ ha]
      linarith only [Real.add_one_le_exp (a * Real.log p)]
    apply le_trans (mul_le_mul_of_nonneg_right
      ((placeLogWeight_le g hp).trans (div_le_div_of_nonneg_right hl ht.le)) (Real.exp_pos _).le)
    rw [Real.rpow_add ht,Real.rpow_one,Real.rpow_def_of_pos ht a, mul_comm (Real.log p) a]
    have he : Real.exp (-σ * Real.log p) = (Real.exp (a * Real.log p) ^ 2)⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]
      unfold a
      ring_nf
    rw [he]
    have he' := Real.exp_pos (a * Real.log p)
    exact le_of_eq (by field_simp)
  · simp only [placeLogWeight,placePrimeMass,dite_eq_right hp,zero_mul,zero_div]
    positivity

end FormalDerivativeRiemann.Dedekind
