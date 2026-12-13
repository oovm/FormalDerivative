import FormalDerivativeSzpiro.MarkedPointForward
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A local change of representatives modulo a fixed family of rows
preserves every maximal minor. The coefficients may depend on the place. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Matrix
open scoped Classical

variable {K R B W : Type*} [Field K] [Fintype R] [Fintype B]

noncomputable def jointMinor (D : R → W → K) (P : B → W → K) (σ : R ⊕ B → W) :
    Matrix (R ⊕ B) (R ⊕ B) K :=
  Matrix.of fun i j => Sum.elim D P i (σ j)

theorem minor_switch (D : R → W → K) (P Q : B → W → K) (σ : R ⊕ B → W)
    (h : ∀ b, ∃ c : R → K, ∀ i, Q b i - P b i = ∑ r, c r * D r i) :
    (jointMinor D Q σ).det = (jointMinor D P σ).det := by
  choose c hc using h
  let L : Matrix (R ⊕ B) (R ⊕ B) K := fromBlocks 1 0 (Matrix.of c) 1
  have he : jointMinor D Q σ = L * jointMinor D P σ := by
    ext x j
    rw [Matrix.mul_apply,Fintype.sum_sum_type]
    cases x with
    | inl r => simp [L,jointMinor,Matrix.one_apply]
    | inr b =>
      simp [L,jointMinor,Matrix.one_apply]
      exact (sub_eq_iff_eq_add.mp (hc b (σ j)))
  have hd : L.det = 1 := by
    rw [show L = fromBlocks 1 0 (Matrix.of c) 1 from rfl,det_fromBlocks_zero₁₂,det_one,det_one,
      one_mul]
  rw [he,det_mul,hd,one_mul]

end FormalDerivative.Szpiro.FieldProfile.Line
