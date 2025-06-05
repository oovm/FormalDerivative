import FormalDerivativeSchanuel.SixExponentials.SixExpDelta
import FormalDerivativeSchanuel.SixExponentials.SixExpGammaMat

/-!
# 六指数定理：频率与节点的指数向量表示

第三十四个逻辑块：把具体频率 `freqFun` 与延拓节点 `nodeSeq` 写成
`SixExpGammaMat` 使用的指数向量形式 `freqOf`/`nodeOf`，从而让第 3.2 步的
范数下界（作用于 `expFinMat (freqOf x mf) (nodeOf y nf)` 的行列式）与第 3.3 步的
上界（作用于 `sixDelta`）指向同一个行列式。
-/

open Finset Matrix

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 频率指数向量：第 `k` 行的频率向量。 -/
noncomputable def mfOf (D : ℕ) : Fin (D * D) → Fin 2 → ℕ :=
  fun k => ![((freqEquiv D).symm k).1.val, ((freqEquiv D).symm k).2.val]

/-- 节点指数向量：直接取节点选择 `nvec`。 -/
def nfOf {N S : ℕ} (nvec : Fin N → NodeVec S) : Fin N → Fin 3 → ℕ :=
  fun n j => nvec n j

/-- `freqOf` 还原为具体频率函数。 -/
theorem freqOf_mfOf {D : ℕ} (x : Fin 2 → ℝ) :
    freqOf x (mfOf D) = freqFun x := by
  funext k
  simp only [freqOf, freqFun, freqVal, mfOf, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- `nodeOf` 还原为延拓节点序列。 -/
theorem nodeOf_nfOf {N S : ℕ} (y : Fin 3 → ℝ) (hN : 0 < N) (a : Fin N → ℝ)
    (nvec : Fin N → NodeVec S) (hnode : ∀ k, a k = nodeVal y (nvec k)) :
    nodeOf y (nfOf nvec) = fun n : Fin N => extendNodes hN a (n : ℕ) := by
  funext n
  rw [extendNodes_of_lt hN a n.isLt, hnode n]
  rfl

/-- 具体行列式等于指数向量形式的行列式。 -/
theorem sixDelta_eq_det_expFinMat {D S : ℕ} {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hD : 0 < D * D) {a : Fin (D * D) → ℝ} {nvec : Fin (D * D) → NodeVec S}
    (hnode : ∀ k, a k = nodeVal y (nvec k)) :
    sixDelta x hD a =
      (expFinMat (freqOf x (mfOf D)) (nodeOf y (nfOf nvec))).det := by
  rw [sixDelta, freqOf_mfOf, nodeOf_nfOf y hD a nvec hnode]
  rfl

/-- 指数向量形式的行列式非零。 -/
theorem det_expFinMat_ne_zero {D S : ℕ} {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hx : RatIndep2 x) (hD : 0 < D * D) {a : Fin (D * D) → ℝ}
    {nvec : Fin (D * D) → NodeVec S} (ha : StrictMono a)
    (hnode : ∀ k, a k = nodeVal y (nvec k)) :
    (expFinMat (freqOf x (mfOf D)) (nodeOf y (nfOf nvec))).det ≠ 0 := by
  rw [← sixDelta_eq_det_expFinMat hD hnode]
  exact sixDelta_ne_zero hx hD ha

/-- 指数向量形式的频率单射。 -/
theorem injective_freqOf_mfOf {D : ℕ} {x : Fin 2 → ℝ} (hx : RatIndep2 x) :
    Function.Injective (freqOf x (mfOf D)) := by
  rw [freqOf_mfOf]
  exact freqFun_injective hx

/-- 指数向量形式的节点严格递增。 -/
theorem strictMono_nodeOf_nfOf {D S : ℕ} {y : Fin 3 → ℝ} (hD : 0 < D * D)
    {a : Fin (D * D) → ℝ} {nvec : Fin (D * D) → NodeVec S}
    (ha : StrictMono a) (hnode : ∀ k, a k = nodeVal y (nvec k)) :
    StrictMono (nodeOf y (nfOf nvec)) := by
  rw [nodeOf_nfOf y hD a nvec hnode]
  exact (extendNodes_strictMono hD ha).comp (fun _ _ h => h)

end SixExponentials
end FormalDerivativeSchanuel
