import FormalDerivativeSzpiro.MarkedPointRatio
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The logarithmic cost of a coefficient table is controlled by
the dimension and degree, independently of its coefficients. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Finset

theorem point_table_size (V : Type*) [Fintype V] (d : ℕ) :
    0 < (pointIndices V (d+1)).card ∧
      (pointIndices V (d+1)).card ≤ (d+1) ^ Fintype.card V := by
  have h1 : pointIndices V 1 = {0} := by
    ext a
    rw [point_index_mem,mem_singleton,Nat.lt_one_iff,Finsupp.degree_eq_zero_iff]
  refine ⟨card_pos.mpr ⟨0,(point_index_mem _).mpr (by simp)⟩,?_⟩
  simpa only [h1,card_singleton,one_mul] using
    point_index_ratio V (Nat.succ_pos d) (show d+1 ≤ (d+1)*1 by simp)

theorem point_table_log (V : Type*) [Fintype V] {d M T : ℕ} {C F : ℝ}
    (hM : 0 < M) (hd : (d:ℝ) ≤ C*T) (hF : Real.log M ≤ F*T) :
    Real.log (M * ((pointIndices V (d+1)).card : ℝ)) ≤
      (F + Fintype.card V * C) * T := by
  obtain ⟨hl,hu⟩ := point_table_size V d
  have hp : 0 < ((pointIndices V (d+1)).card : ℝ) := by exact_mod_cast hl
  have hw : ((pointIndices V (d+1)).card : ℝ) ≤ ((d:ℝ)+1)^Fintype.card V := by
    exact_mod_cast hu
  have h := Real.log_le_log hp hw
  rw [Real.log_pow] at h
  have he : Real.log ((d:ℝ)+1) ≤ C*T := by
    have ha := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d+1)
    linarith only [hd,ha]
  rw [Real.log_mul (by positivity : (M:ℝ) ≠ 0) hp.ne']
  linarith only [hF,h,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)]

end FormalDerivative.Szpiro.FieldProfile.Line
