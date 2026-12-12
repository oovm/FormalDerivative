import FormalDerivativeSzpiro.MarkedWittProbe

/-! At a single target, the first unconstrained pure coefficient can
be nonzero even when every difference vanishes identically. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Matrix

variable {K I J L : Type*} [Field K] [Fintype I] [DecidableEq J]

noncomputable def silentRow (m : ℕ) (D : Matrix J I K) : Matrix J I K[X][X] :=
  (1 + (X : K[X][X])^m) • D.map (C.comp C)

theorem silent_product {D : Matrix J I K} {P : Matrix I J K}
    (h : D * P = 1) (m : ℕ) :
    silentRow m D * P.map (C.comp C) = (1 + (X : K[X][X])^m) • (1 : Matrix J J K[X][X]) := by
  rw [silentRow, Matrix.smul_mul]
  congr 1
  ext r c
  rw [← RingHom.map_matrix_mul, h, Matrix.one_apply, Matrix.one_apply,
    apply_ite (C.comp C), map_one, map_zero]

theorem silent_target {D : Matrix J I K} {P : Matrix I J K}
    (h : D * P = 1) (m : ℕ) (r c : J) :
    (silentRow m D * P.map (C.comp C) - (1 : Matrix J J K[X][X])) r c =
      if r = c then (X : K[X][X])^m else 0 := by
  rw [silent_product h, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split <;> simp

theorem silent_decoder {D : Matrix J I K} {P : L → Matrix I J K}
    (h : ∀ l, D * P l = 1) (l₀ : L) {m : ℕ} (hm : 0 < m) (p : ℕ) :
    (∀ l, probeDiff (silentRow m D) (P l₀) (P l) = 0) ∧
    (∀ r c, faceWeight p m ((silentRow m D * (P l₀).map (C.comp C) -
      (1 : Matrix J J K[X][X])) r c)) ∧
    pureMatrix m (silentRow m D) * P l₀ = 1 := by
  refine ⟨fun l => ?_, fun r c => ?_, ?_⟩
  · rw [probeDiff, silent_product (h l₀), silent_product (h l), sub_self]
  · rw [silent_target (h l₀)]
    intro i hi
    split <;> simp [coeff_X_pow, hi.ne, hi.ne']
  · rw [← pure_product, silent_product (h l₀)]
    ext r c
    simp only [pureMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp [coeff_one, hm.ne', coeff_X_pow]

end FormalDerivative.Szpiro.FieldProfile.Line
