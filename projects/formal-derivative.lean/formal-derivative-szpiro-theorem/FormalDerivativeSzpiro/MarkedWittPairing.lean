import FormalDerivativeSzpiro.MarkedWittFamily

/-! Keep one polynomial matrix for all alternatives. Extracting a pure
second-slot coefficient commutes with multiplication by constant probes. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Matrix

variable {K R I J L : Type*} [Field K] [Fintype I]

noncomputable def pureMatrix (m : ℕ) (G : Matrix R I K[X][X]) : Matrix R I K :=
  G.map (fun F => eval 0 (F.coeff m))

noncomputable def probeDiff (G : Matrix R I K[X][X]) (P Q : Matrix I J K) :
    Matrix R J K[X][X] :=
  G * P.map (C.comp C) - G * Q.map (C.comp C)

theorem pure_product (m : ℕ) (G : Matrix R I K[X][X]) (P : Matrix I J K) :
    pureMatrix m (G * P.map (C.comp C)) = pureMatrix m G * P := by
  ext r c
  simp only [pureMatrix, Matrix.map_apply, Matrix.mul_apply, RingHom.comp_apply,
    finsetSum_coeff, coeff_mul_C]
  change evalRingHom (0 : K) (∑ i, (G r i).coeff m * C (P i c)) = _
  rw [map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C]

theorem pure_difference (m : ℕ) (G : Matrix R I K[X][X]) (P Q : Matrix I J K) :
    pureMatrix m (probeDiff G P Q) = pureMatrix m G * (P - Q) := by
  rw [Matrix.mul_sub, ← pure_product, ← pure_product]
  ext r c
  simp only [pureMatrix, probeDiff, Matrix.map_apply, Matrix.sub_apply, coeff_sub, eval_sub]

theorem pure_zero_iff (m : ℕ) (G : Matrix R I K[X][X]) (P : L → Matrix I J K) (l₀ : L) :
    (∀ l, pureMatrix m (probeDiff G (P l₀) (P l)) = 0) ↔
      ∀ l, pureMatrix m G * P l₀ = pureMatrix m G * P l := by
  simp only [pure_difference, Matrix.mul_sub, sub_eq_zero]

end FormalDerivative.Szpiro.FieldProfile.Line
