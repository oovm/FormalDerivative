import FormalDerivativeParity.Problems.FrobeniusRational

/-!
# 相邻次数的两个指定首项

同一个加法双射作用于目标和两端。变量伸缩保持乘法，另乘一个共同单位
保持不可约性；不把这两步合成的变换当作环同态。
-/

namespace FormalDerivativeParity.PrescribedLeading

open Polynomial F2Leading

noncomputable section

variable {k : Type*} [Field k] {r d : k}

def stretch (hr : r ≠ 0) : k[X] ≃ₐ[k] k[X] :=
  let _ := invertibleOfNonzero hr
  algEquivCMulXAddC r 0

theorem stretch_apply (hr : r ≠ 0) (A : k[X]) :
    stretch hr A = A.comp (C r * X) := by
  let _ := invertibleOfNonzero hr
  simp only [stretch, algEquivCMulXAddC_apply, C_0, add_zero]
  rfl

/-- The common unit is applied to both endpoints, even though their degrees differ. -/
def change (hr : r ≠ 0) (hd : d ≠ 0) : k[X] ≃+ k[X] where
  toFun A := C d * stretch hr A
  invFun B := (stretch hr).symm (C d⁻¹ * B)
  left_inv A := by
    dsimp only
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, C_1, one_mul, AlgEquiv.symm_apply_apply]
  right_inv B := by
    dsimp only
    rw [AlgEquiv.apply_symm_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd, C_1, one_mul]
  map_add' A B := by rw [map_add, mul_add]

theorem change_apply (hr : r ≠ 0) (hd : d ≠ 0) (A : k[X]) :
    change hr hd A = C d * stretch hr A := rfl

theorem degree_change (hr : r ≠ 0) (hd : d ≠ 0) (A : k[X]) :
    (change hr hd A).natDegree = A.natDegree := by
  rw [change_apply, stretch_apply, natDegree_C_mul hd, natDegree_comp, natDegree_C_mul hr,
    natDegree_X, mul_one]

theorem leading_change (hr : r ≠ 0) (hd : d ≠ 0) (A : k[X]) :
    (change hr hd A).leadingCoeff = d * (A.leadingCoeff * r ^ A.natDegree) := by
  rw [change_apply, stretch_apply, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (by rw [natDegree_C_mul hr, natDegree_X]; decide),
    leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]

theorem irreducible_change (hr : r ≠ 0) (hd : d ≠ 0) (A : k[X]) :
    Irreducible (change hr hd A) ↔ Irreducible A := by
  have u : IsUnit (C d) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd)
  have n : ¬ Irreducible (C d) := fun h => h.not_isUnit u
  rw [change_apply, irreducible_mul_iff, MulEquiv.irreducible_iff (stretch hr)]
  simp [u, n]

/-- If there is a third field element, every target is locally admissible.
Otherwise both nonzero scalars equal one, so the change is the identity. -/
theorem admissible_change (hr : r ≠ 0) (hd : d ≠ 0) (H : k[X]) :
    GoldbachLocallyAdmissible (change hr hd H) ↔ GoldbachLocallyAdmissible H := by
  by_cases third : ∃ a : k, a ≠ 0 ∧ a ≠ 1
  · obtain ⟨a, az, ao⟩ := third
    exact iff_of_true (locallyAdmissible_of_third_element _ az ao)
      (locallyAdmissible_of_third_element _ az ao)
  push Not at third
  rw [change_apply, stretch_apply, third _ hr, third _ hd, C_1, one_mul, one_mul, comp_X]

end

end FormalDerivativeParity.PrescribedLeading
