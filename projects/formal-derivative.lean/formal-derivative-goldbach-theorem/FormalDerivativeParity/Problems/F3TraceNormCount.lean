import FormalDerivativeParity.Problems.F3GaussSumSq
import FormalDerivativeParity.Problems.F3HighEndCount
import Mathlib

set_option linter.style.haveILetI false

/-!
# 迹-范数混合计数：特征和闭式（路线 i，block16）

§4 的核心局部条件是
$$\operatorname{Tr}\beta=t,\qquad N(u-\beta)=c.$$
本模块把它拆成两步精确计算：

* `traceCharNormSum`：对加法特征参数 $v\in\mathbb F_3$，计算
  $\sum_\beta \psi(-v\operatorname{Tr}\beta)\,\tilde\chi(u-\beta)$；
  $v=0$ 时为 $0$（特征和），$v\ne0$ 时为
  $\psi(-v\operatorname{Tr}u)\,\tilde\chi(v)\,G$（平移 + 缩放律）。
* 下一逻辑块用 $\mathbb F_3$ 上的正交性反演迹纤维，得到
  $\sum_{\operatorname{Tr}\beta=t}\tilde\chi(u-\beta)$ 的两项闭式，
  再用 $(\tilde\chi^2\pm\tilde\chi)/2$ 给出 $N(u-\beta)=1,2$ 的精确计数。

这些恒等式把 §4 的迹-范数混合条件化为主项 $3^{n-1}$ 与误差
$O(3^{n/2})$，但**不**直接蕴含 `cubeHit`：不可约性是更高阶的全局条件。
-/

noncomputable section

namespace FormalDerivativeParity

/-- 基域标量穿过迹：$\operatorname{Tr}(v\gamma)=v\operatorname{Tr}\gamma$。 -/
lemma trace_algebraMap_mul {n : ℕ} [NeZero n]
    (v : ZMod 3) (γ : FiniteField.Extension (ZMod 3) 3 n) :
    Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) v * γ) =
      v * Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) γ := by
  rw [← Algebra.smul_def, map_smul]
  simp [smul_eq_mul]

/-- 加法特征扭转的迹-范数混合和
$T_v(u)=\sum_\beta\psi(-v\operatorname{Tr}\beta)\tilde\chi(u-\beta)$。 -/
def traceCharNormSum {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (v : ZMod 3) (u : FiniteField.Extension (ZMod 3) 3 n) : ℂ :=
  ∑ β : FiniteField.Extension (ZMod 3) 3 n,
    psi (-v * Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β) *
      chiTilde (u - β)

/-- $v=0$ 时混合和退化为 $\sum_\beta\tilde\chi(u-\beta)=0$。 -/
theorem traceCharNormSum_zero {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (hn : 0 < n)
    (u : FiniteField.Extension (ZMod 3) 3 n) :
    traceCharNormSum (0 : ZMod 3) u = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  unfold traceCharNormSum
  have h1 : ∀ β : FiniteField.Extension (ZMod 3) 3 n,
      psi (-(0 : ZMod 3) * Algebra.trace (ZMod 3)
        (FiniteField.Extension (ZMod 3) 3 n) β) = 1 := by
    intro β
    rw [neg_zero, zero_mul, psi_zero]
  simp_rw [h1, one_mul]
  set e : Equiv (FiniteField.Extension (ZMod 3) 3 n)
      (FiniteField.Extension (ZMod 3) 3 n) :=
    { toFun := fun β => u - β,
      invFun := fun γ => u - γ,
      left_inv := fun β => by simp,
      right_inv := fun γ => by simp }
  calc ∑ β : FiniteField.Extension (ZMod 3) 3 n, chiTilde (u - β)
      = ∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ :=
        Equiv.sum_comp e (fun γ => chiTilde γ)
    _ = 0 := sum_chiTilde_eq_zero hn

/-- $v\ne0$ 时混合和的闭式：
$T_v(u)=\psi(-v\operatorname{Tr}u)\,\tilde\chi(v)\,G$。 -/
theorem traceCharNormSum_eq {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (v : ZMod 3) (hv : v ≠ 0) (u : FiniteField.Extension (ZMod 3) 3 n) :
    traceCharNormSum v u =
      psi (-v * Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) u) *
        chiTilde (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) v) *
        gaussSum (n := n) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  let L := FiniteField.Extension (ZMod 3) 3 n
  set e : Equiv L L :=
    { toFun := fun β => u - β,
      invFun := fun γ => u - γ,
      left_inv := fun β => by simp,
      right_inv := fun γ => by simp }
  have hvL : algebraMap (ZMod 3) L v ≠ 0 := by
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (ZMod 3) L)).not.mpr hv
  unfold traceCharNormSum
  calc ∑ β : L, psi (-v * Algebra.trace (ZMod 3) L β) * chiTilde (u - β)
      = ∑ γ : L, psi (-v * Algebra.trace (ZMod 3) L (u - γ)) *
          chiTilde (u - (u - γ)) := (Equiv.sum_comp e _).symm
    _ = ∑ γ : L, psi (-v * (Algebra.trace (ZMod 3) L u -
          Algebra.trace (ZMod 3) L γ)) * chiTilde γ := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [map_sub (Algebra.trace (ZMod 3) L), show u - (u - γ) = γ by simp]
    _ = ∑ γ : L, (psi (-v * Algebra.trace (ZMod 3) L u) *
          psi (v * Algebra.trace (ZMod 3) L γ)) * chiTilde γ := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [show -v * (Algebra.trace (ZMod 3) L u - Algebra.trace (ZMod 3) L γ) =
            -v * Algebra.trace (ZMod 3) L u + v * Algebra.trace (ZMod 3) L γ by ring,
          psi_add]
    _ = psi (-v * Algebra.trace (ZMod 3) L u) *
          ∑ γ : L, psi (Algebra.trace (ZMod 3) L
            (algebraMap (ZMod 3) L v * γ)) * chiTilde γ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro γ _
        rw [trace_algebraMap_mul]
        ring
    _ = psi (-v * Algebra.trace (ZMod 3) L u) *
          (chiTilde (algebraMap (ZMod 3) L v) * gaussSum (n := n)) := by
        rw [gaussSum_scale (algebraMap (ZMod 3) L v) hvL]
    _ = psi (-v * Algebra.trace (ZMod 3) L u) *
          chiTilde (algebraMap (ZMod 3) L v) * gaussSum (n := n) := by ring

end FormalDerivativeParity
