import FormalDerivativeSchanuel.SixExponentials.SixExpGamma
import FormalDerivativeSchanuel.SixExponentials.DetNonzero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# 六指数定理：清分母矩阵与行列式非零

第二十六个逻辑块：定义清分母矩阵

`γ_{m,n} = A^{E0-s(m,n)} ∏ β_{ij}^{mf_i nf_j}`，

证明：

* 每个元素是代数整数；
* 在嵌入 `ι` 下 `γ` 映射为 `A^{E0} • exp(λ_m t_n)`；
* 行列式映射为 `A^{E0·N} · det(exp(λ_m t_n))`；
* 若频率单射、节点严格递增，则 `det γ ≠ 0`。
-/

open Matrix Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 清分母矩阵。 -/
noncomputable def gammaMat {E : Type*} [CommRing E] {N : ℕ} (A E0 : ℕ)
    (β : Fin 2 → Fin 3 → E) (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ) :
    Matrix (Fin N) (Fin N) E :=
  fun m n => gammaEntry A E0 β mf nf m n

/-- 频率行向量。 -/
noncomputable def freqOf {N : ℕ} (x : Fin 2 → ℝ) (mf : Fin N → Fin 2 → ℕ)
    (m : Fin N) : ℝ :=
  ∑ i : Fin 2, (mf m i : ℝ) * x i

/-- 节点列向量。 -/
noncomputable def nodeOf {N : ℕ} (y : Fin 3 → ℝ) (nf : Fin N → Fin 3 → ℕ)
    (n : Fin N) : ℝ :=
  ∑ j : Fin 3, (nf n j : ℝ) * y j

/-- 指数值矩阵（有限索引形式）。 -/
noncomputable def expFinMat {N : ℕ} (freq : Fin N → ℝ) (node : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun m n => Real.exp (freq m * node n)

/-- `gammaMat` 的每个元素都是代数整数。 -/
theorem isIntegral_gammaMat {E : Type*} [CommRing E] {N : ℕ} (A E0 : ℕ)
    (β : Fin 2 → Fin 3 → E) (hb : ∀ i j, IsIntegral ℤ (β i j))
    (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ)
    (hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0) :
    ∀ m n, IsIntegral ℤ (gammaMat A E0 β mf nf m n) :=
  fun m n => isIntegral_gammaEntry A E0 β hb mf nf hle m n

/-- `gammaMat` 在嵌入下等于缩放后的复化指数值矩阵。 -/
theorem map_gammaMat {E : Type*} [CommRing E] {N : ℕ} (ι : E →+* ℂ) (A E0 : ℕ)
    {x : Fin 2 → ℝ} {y : Fin 3 → ℝ} {β : Fin 2 → Fin 3 → E}
    (hβ : ∀ i j, ι (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ))
    (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ)
    (hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0) :
    ι.mapMatrix (gammaMat A E0 β mf nf) =
      (A : ℂ) ^ E0 •
        (expFinMat (freqOf x mf) (nodeOf y nf)).map (algebraMap ℝ ℂ) := by
  ext m n
  change ι (gammaEntry A E0 β mf nf m n) =
    ((A : ℂ) ^ E0 •
      (expFinMat (freqOf x mf) (nodeOf y nf)).map (algebraMap ℝ ℂ)) m n
  rw [Matrix.smul_apply, Matrix.map_apply, expFinMat, smul_eq_mul, freqOf, nodeOf]
  exact map_gammaEntry ι A E0 hβ mf nf hle m n

/-- 行列式在嵌入下的值。 -/
theorem map_det_gammaMat {E : Type*} [CommRing E] {N : ℕ} (ι : E →+* ℂ) (A E0 : ℕ)
    {x : Fin 2 → ℝ} {y : Fin 3 → ℝ} {β : Fin 2 → Fin 3 → E}
    (hβ : ∀ i j, ι (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ))
    (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ)
    (hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0) :
    ι ((gammaMat A E0 β mf nf).det) =
      (A : ℂ) ^ (E0 * N) * ((expFinMat (freqOf x mf) (nodeOf y nf)).det : ℂ) := by
  rw [RingHom.map_det, map_gammaMat ι A E0 hβ mf nf hle, Matrix.det_smul]
  have hmapdet : ((expFinMat (freqOf x mf) (nodeOf y nf)).map (algebraMap ℝ ℂ)).det =
      ((expFinMat (freqOf x mf) (nodeOf y nf)).det : ℂ) := by
    change ((algebraMap ℝ ℂ).mapMatrix
      (expFinMat (freqOf x mf) (nodeOf y nf))).det = _
    rw [← RingHom.map_det]
    rfl
  rw [hmapdet, Fintype.card_fin]
  congr 1
  rw [← pow_mul]

/-- 清分母矩阵的行列式非零。 -/
theorem det_gammaMat_ne_zero {E : Type*} [CommRing E] {N : ℕ} (ι : E →+* ℂ) (A E0 : ℕ)
    {x : Fin 2 → ℝ} {y : Fin 3 → ℝ} {β : Fin 2 → Fin 3 → E}
    (hβ : ∀ i j, ι (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ))
    (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ)
    (hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0)
    (hA : 1 ≤ A) (hfreq : Function.Injective (freqOf x mf))
    (hnode : StrictMono (nodeOf y nf)) :
    (gammaMat A E0 β mf nf).det ≠ 0 := by
  intro h
  have hmap := map_det_gammaMat ι A E0 hβ mf nf hle
  rw [h, map_zero] at hmap
  have hc : (A : ℂ) ^ (E0 * N) ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp hA)
  have hδ : (expFinMat (freqOf x mf) (nodeOf y nf)).det ≠ 0 :=
    det_exp_ne_zero (freqOf x mf) (nodeOf y nf) hfreq hnode
  have hzero : ((expFinMat (freqOf x mf) (nodeOf y nf)).det : ℂ) = 0 :=
    (mul_eq_zero.mp hmap.symm).resolve_left hc
  exact hδ (Complex.ofReal_eq_zero.mp hzero)

end SixExponentials
end FormalDerivativeSchanuel
