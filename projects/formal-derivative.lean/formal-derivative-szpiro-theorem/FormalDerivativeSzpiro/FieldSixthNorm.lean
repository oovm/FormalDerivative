import FormalDerivativeSzpiro.FieldSixth

/-! The normalized difference ideal and its reduced support over a fixed field. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField
open scoped Classical WithZero
variable {K : Type*} [Field K] [NumberField K]

structure Pair (K : Type*) [Field K] where
  u : K
  v : K
  hu : u ≠ 0
  hv : v ≠ 0
  hw : u^3-v^2 ≠ 0

namespace Pair
variable (x : Pair K)

theorem finite : {P : Place K | sixthOrder P x.u x.v ≠ 0}.Finite := by
  refine (((finite_nonunit x.hu).union (finite_nonunit x.hv)).union
    (finite_nonunit x.hw)).subset ?_
  intro P hp
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, not_or, not_not] at h
  exact hp (by simp [sixthOrder, common, ord, h.1.1, h.1.2, h.2])

noncomputable def support : Finset (Place K) := x.finite.toFinset

theorem mem_support (P : Place K) : P ∈ x.support ↔ sixthOrder P x.u x.v ≠ 0 :=
  x.finite.mem_toFinset

noncomputable def differenceIdeal : Ideal (𝓞 K) :=
  ∏ P ∈ x.support, P.asIdeal ^ (sixthOrder P x.u x.v).toNat

noncomputable def radicalIdeal : Ideal (𝓞 K) :=
  ∏ P ∈ x.support, P.asIdeal

noncomputable def excess (L : ℝ) : ℝ := ∑ᶠ P, sixthTerm L x.u x.v P

theorem term_support (L : ℝ) :
    Function.support (sixthTerm L x.u x.v) ⊆ ↑x.support := by
  intro P hp
  apply (x.mem_support P).mpr
  intro he
  exact hp (by simp [sixthTerm,he])

theorem term_finite (L : ℝ) : Function.HasFiniteSupport (sixthTerm L x.u x.v) :=
  x.support.finite_toSet.subset (x.term_support L)

theorem excess_eq (L : ℝ) :
    x.excess L = Real.log (Ideal.absNorm x.differenceIdeal : ℝ) -
      L * Real.log (Ideal.absNorm x.radicalIdeal : ℝ) := by
  have hr : x.radicalIdeal = ∏ P ∈ x.support, P.asIdeal ^ (1 : ℕ) := by
    simp [radicalIdeal]
  rw [excess, finsum_eq_sum_of_support_subset _ (x.term_support L),differenceIdeal,hr,
    norm_log x.support (fun P => (sixthOrder P x.u x.v).toNat),
    norm_log x.support (fun _ => 1),Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P hp
  have hd : ((sixthOrder P x.u x.v).toNat : ℝ) = (sixthOrder P x.u x.v : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sixth_nonneg P x.hu x.hv x.hw)
  simp only [sixthTerm, ite_eq_right ((x.mem_support P).mp hp), hd, Nat.cast_one]
  ring

theorem excess_le_iff (L : ℝ) {C : ℝ} (hc : 0 < C) :
    x.excess L ≤ Real.log C ↔ (Ideal.absNorm x.differenceIdeal : ℝ) ≤
      C * (Ideal.absNorm x.radicalIdeal : ℝ)^L := by
  have hd : 0 < (Ideal.absNorm x.differenceIdeal : ℝ) :=
    norm_pos x.support (fun P => (sixthOrder P x.u x.v).toNat)
  have hr : 0 < (Ideal.absNorm x.radicalIdeal : ℝ) := by
    simpa only [pow_one,radicalIdeal] using norm_pos x.support (fun _ => 1)
  have hp := Real.rpow_pos_of_pos hr L
  rw [← Real.log_le_log_iff hd (mul_pos hc hp), Real.log_mul hc.ne' hp.ne',
    Real.log_rpow hr, x.excess_eq, sub_le_iff_le_add]

end Pair
end FormalDerivative.Szpiro.FieldProfile
