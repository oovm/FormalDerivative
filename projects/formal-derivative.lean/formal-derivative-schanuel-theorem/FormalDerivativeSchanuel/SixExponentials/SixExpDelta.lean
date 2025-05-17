import FormalDerivativeSchanuel.SixExponentials.SixExpSetup
import FormalDerivativeSchanuel.SixExponentials.DetUpperBound
import FormalDerivativeSchanuel.SixExponentials.NodeExtension
import FormalDerivativeSchanuel.SixExponentials.DetNonzero

/-!
# 六指数定理：具体行列式 `δ` 的非零性与上界

第二十四个逻辑块：把频率与节点组装成具体矩阵

`δ = det(exp(λ_m t_n))`，

证明：

* `δ ≠ 0`（实指数和零点计数）；
* 第 3.3 步的定量上界
  `|δ| ≤ N! ∏_k (L^k e^{LT}/k!) (2T)^{N(N-1)/2}`，
  其中 `L = (D-1)(|x₁|+|x₂|)`、`T = (S-1)(|y₁|+|y₂|+|y₃|)`。
-/

open Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 频率索引与 `Fin (D*D)` 的等价。 -/
noncomputable def freqEquiv (D : ℕ) : FreqIdx D ≃ Fin (D * D) :=
  Fintype.equivFinOfCardEq (by simp [FreqIdx])

/-- 具体配置下的频率函数。 -/
noncomputable def freqFun {D : ℕ} (x : Fin 2 → ℝ) (k : Fin (D * D)) : ℝ :=
  freqVal x ((freqEquiv D).symm k)

/-- 具体配置下的频率函数是单射。 -/
theorem freqFun_injective {D : ℕ} {x : Fin 2 → ℝ} (hx : RatIndep2 x) :
    Function.Injective (freqFun (D := D) x) := by
  intro k l hkl
  have h := freqVal_injective hx hkl
  exact (freqEquiv D).symm.injective h

/-- 节点常数 `T = (S-1)(|y₁|+|y₂|+|y₃|)`。 -/
noncomputable def nodeBound (S : ℕ) (y : Fin 3 → ℝ) : ℝ :=
  ((S : ℝ) - 1) * (|y 0| + |y 1| + |y 2|)

/-- 频率常数 `L = (D-1)(|x₁|+|x₂|)`。 -/
noncomputable def freqBound (D : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  ((D : ℝ) - 1) * (|x 0| + |x 1|)

/-- 具体配置：节点延拓序列。 -/
noncomputable def nodeSeq {D : ℕ} (hD : 0 < D * D) (a : Fin (D * D) → ℝ) : ℕ → ℝ :=
  extendNodes hD a

/-- 具体行列式 `δ = det(exp(λ_m t_n))`。 -/
noncomputable def sixDelta {D : ℕ} (x : Fin 2 → ℝ) (hD : 0 < D * D)
    (a : Fin (D * D) → ℝ) : ℝ :=
  (expValMat (D * D) (freqFun x) (nodeSeq hD a)).det

/-- `δ ≠ 0`。 -/
theorem sixDelta_ne_zero {D : ℕ} {x : Fin 2 → ℝ} (hx : RatIndep2 x)
    (hD : 0 < D * D) {a : Fin (D * D) → ℝ} (ha : StrictMono a) :
    sixDelta x hD a ≠ 0 := by
  have hfreq : Function.Injective (freqFun (D := D) x) := freqFun_injective hx
  have hmat : expValMat (D * D) (freqFun x) (nodeSeq hD a) =
      Matrix.of (fun i j : Fin (D * D) => Real.exp (freqFun x i * a j)) := by
    ext i j
    simp only [expValMat, nodeSeq, Matrix.of_apply]
    rw [extendNodes_apply_fin]
  intro h
  rw [sixDelta] at h
  rw [hmat] at h
  exact det_exp_ne_zero (freqFun x) a hfreq ha h

/-- 具体行列式的第 3.3 步上界。 -/
theorem sixDelta_abs_le {D S : ℕ} {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    {a : Fin (D * D) → ℝ} {nvec : Fin (D * D) → NodeVec S}
    (hD : 0 < D * D) (hD1 : 1 ≤ D) (hS1 : 1 ≤ S)
    (ha : StrictMono a) (hnode : ∀ k, a k = nodeVal y (nvec k)) :
    |sixDelta x hD a| ≤
      (Nat.factorial (D * D) : ℝ) *
        (∏ k : Fin (D * D),
          (freqBound D x ^ k.val * Real.exp (freqBound D x * nodeBound S y) /
            (Nat.factorial k.val : ℝ))) *
        (2 * nodeBound S y) ^ ((D * D) * (D * D - 1) / 2) := by
  have hL : ∀ m : Fin (D * D), |freqFun (D := D) x m| ≤ freqBound D x := by
    intro m
    simpa [freqFun, freqBound] using abs_freqVal_le hD1 x ((freqEquiv D).symm m)
  have hu : ∀ j : ℕ, j ≤ D * D - 1 →
      |nodeSeq hD a j| ≤ nodeBound S y := by
    intro j hj
    have hj' : j < D * D := by omega
    rw [nodeSeq, extendNodes_of_lt hD a hj', hnode ⟨j, hj'⟩]
    simpa [nodeBound] using abs_nodeVal_le hS1 y (nvec ⟨j, hj'⟩)
  have huN : ∀ n : Fin (D * D), |nodeSeq hD a n| ≤ nodeBound S y := by
    intro n
    rw [nodeSeq, extendNodes_of_lt hD a n.isLt, hnode n]
    simpa [nodeBound] using abs_nodeVal_le hS1 y (nvec n)
  exact abs_det_expValMat_le hD (freqFun x) (nodeSeq hD a)
    (extendNodes_strictMono hD ha) hL hu huN

end SixExponentials
end FormalDerivativeSchanuel
