import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree

/-!
# 两图迹行列式的坐标比较

有限图与无穷图的底域 `F(X)`、`F(Y)` 是 `K` 内的同一中间域。
本文件只记录迹在这一识别下的迁移，以及一般基变换的行列式平方公式。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 标准图迹沿 `F⟮X⟯ ≃ F(x)` 回拉。 -/
theorem trace_standardChart_eq (x : K) :
    Algebra.trace F⟮X⟯ K x =
      (standardChartAlgEquiv F K).symm
        (Algebra.trace ↥(standardChartField F K) K x) := by
  let e : F⟮X⟯ ≃+* ↥(standardChartField F K) := (standardChartAlgEquiv F K).toRingEquiv
  have he : (algebraMap ↥(standardChartField F K) K).comp e = algebraMap F⟮X⟯ K :=
    standardChart_algebraMap_comp F K
  have h := Algebra.trace_eq_of_ringEquiv e he x
  have h' := congrArg e.symm h
  simpa [e] using h'

/-- 无穷图迹与标准图迹在同一 `K` 元素上的识别。 -/
theorem trace_infinityChart_eq (x : K) :
    Algebra.trace ↥(infinityChartField F K) K x =
      (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm
        (Algebra.trace ↥(standardChartField F K) K x) := by
  let e : ↥(infinityChartField F K) ≃+* ↥(standardChartField F K) :=
    (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).toRingEquiv
  have he : (algebraMap ↥(standardChartField F K) K).comp e =
      algebraMap ↥(infinityChartField F K) K := rfl
  have h := Algebra.trace_eq_of_ringEquiv e he x
  have h' := congrArg e.symm h
  simpa [e] using h'

section BasisChange

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (u v : ι → K) (T₀ : Matrix ι ι F⟮X⟯) (U : Matrix ι ι ↥(infinityChartField F K))

/-- 两个底域识别的复合 `F(X) → F∞`。 -/
noncomputable def chartFieldEquiv : F⟮X⟯ ≃+* ↥(infinityChartField F K) :=
  (standardChartAlgEquiv F K).toRingEquiv.trans
    (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm.toRingEquiv

private theorem chartFieldEquiv_apply (z : F⟮X⟯) :
    chartFieldEquiv F K z =
      (IntermediateField.equivOfEq (infinityChartField_eq_standard F K)).symm
        ((standardChartAlgEquiv F K) z) := rfl

/-- 若 `v_j = Σ_i U_ij u_i`，则迹矩阵在 `K` 中的像满足基变换公式。 -/
theorem infinityTraceMatrix_map_eq_transpose_mul
    (hchange : ∀ j, v j = ∑ i, (U i j : K) • u i)
    (hT₀ : ∀ i j, T₀ i j = Algebra.trace F⟮X⟯ K (u i * u j)) :
    (fun i j => (Algebra.trace ↥(infinityChartField F K) K (v i * v j) : K)) =
      (U.map (algebraMap ↥(infinityChartField F K) K))ᵀ *
        (T₀.map (algebraMap F⟮X⟯ K)) *
        (U.map (algebraMap ↥(infinityChartField F K) K)) := by
  let eInf : ↥(infinityChartField F K) →+* K :=
    algebraMap ↥(infinityChartField F K) K
  let e₀ : F⟮X⟯ →+* K := algebraMap F⟮X⟯ K
  have hv : v = u ᵥ* U.map eInf := by
    funext j
    rw [hchange j]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Algebra.smul_def]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hmat := Algebra.traceMatrix_of_matrix_vecMul
    (A := ↥(infinityChartField F K)) (B := K) (b := u) (P := U)
  rw [← hv] at hmat
  have h := congrArg (fun M : Matrix ι ι ↥(infinityChartField F K) => M.map eInf) hmat
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  have hcompStandard : ∀ z : F⟮X⟯,
      algebraMap ↥(standardChartField F K) K (standardChartAlgEquiv F K z) = e₀ z := by
    intro z
    exact congrArg (fun g : F⟮X⟯ →+* K => g z) (standardChart_algebraMap_comp F K)
  have hmapStandard : ∀ w : ↥(standardChartField F K),
      e₀ ((standardChartAlgEquiv F K).symm w) = (w : K) := by
    intro w
    rw [← hcompStandard]
    exact congrArg (algebraMap ↥(standardChartField F K) K)
      (Equiv.apply_symm_apply (standardChartAlgEquiv F K).toEquiv w)
  have htr : ∀ z : K,
      eInf (Algebra.trace ↥(infinityChartField F K) K z) =
        e₀ (Algebra.trace F⟮X⟯ K z) := by
    intro z
    rw [trace_infinityChart_eq]
    have hstd := congrArg e₀ (trace_standardChart_eq F K z)
    rw [hstd, hmapStandard]
    rfl
  have hTmap : (Algebra.traceMatrix ↥(infinityChartField F K) u).map eInf =
      T₀.map e₀ := by
    ext i j
    change eInf (Algebra.trace ↥(infinityChartField F K) K (u i * u j)) = e₀ (T₀ i j)
    rw [htr (u i * u j), hT₀ i j]
  rw [hTmap] at h
  funext i j
  change eInf (Algebra.trace ↥(infinityChartField F K) K (v i * v j)) = _
  exact congrArg (fun M : Matrix ι ι K => M i j) h

/-- 基变换下的迹行列式平方公式，直接在公共扩域 `K` 中取等式。 -/
theorem infinityTraceMatrix_det_map_eq
    (hchange : ∀ j, v j = ∑ i, (U i j : K) • u i)
    (hT₀ : ∀ i j, T₀ i j = Algebra.trace F⟮X⟯ K (u i * u j)) :
    (Matrix.det (fun i j => Algebra.trace ↥(infinityChartField F K) K (v i * v j)) : K) =
      (U.det : K) ^ 2 * algebraMap F⟮X⟯ K T₀.det := by
  let eInf : ↥(infinityChartField F K) →+* K :=
    algebraMap ↥(infinityChartField F K) K
  let e₀ : F⟮X⟯ →+* K := algebraMap F⟮X⟯ K
  let S : Matrix ι ι ↥(infinityChartField F K) :=
    Algebra.traceMatrix ↥(infinityChartField F K) v
  have h := congrArg Matrix.det (infinityTraceMatrix_map_eq_transpose_mul F K u v T₀ U
    hchange hT₀)
  change (S.map eInf).det =
    (((U.map eInf)ᵀ * T₀.map e₀) * U.map eInf).det at h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have hdetS : eInf S.det = (S.map eInf).det := RingHom.map_det eInf S
  have hdetU : eInf U.det = (U.map eInf).det := RingHom.map_det eInf U
  have hdetT : e₀ T₀.det = (T₀.map e₀).det := RingHom.map_det e₀ T₀
  rw [← hdetS, ← hdetU, ← hdetT] at h
  change eInf S.det = eInf U.det * e₀ T₀.det * eInf U.det at h
  change (S.map eInf).det = eInf U.det ^ 2 * e₀ T₀.det
  rw [← hdetS]
  exact h.trans (by ring)

end BasisChange

#print axioms trace_standardChart_eq
#print axioms trace_infinityChart_eq
#print axioms infinityTraceMatrix_map_eq_transpose_mul
#print axioms infinityTraceMatrix_det_map_eq

end

end FormalDerivative
