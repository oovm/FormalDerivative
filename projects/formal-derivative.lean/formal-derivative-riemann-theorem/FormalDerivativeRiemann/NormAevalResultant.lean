import FormalDerivativeRiemann.OddCharNormReading
import FormalDerivativeRiemann.NormResultant
import Mathlib.FieldTheory.IsAlgClosed.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 一般模的逐元素特征读数

`NormResultant` 给出 `N_{k(x)/k}(f(x)) = Res(P, f)`（`P = minpoly x`）。
本文件把它提升到扩张 `K/k` 并读出二次特征：

* `norm_aeval_eq_resultant_pow`：
  `Norm_{K/k}(D(x)) = res(minpoly x, D) ^ (n / d)`（`n = [K:k]`、`d = deg P`）；
* `quadraticChar_aeval_eq_resultant`：
  `η_K(D(x)) = η_k(res(minpoly x, D)) ^ (n / d)`；
* `resultant_reciprocity`：`res(P, D) = (-1)^{deg P · deg D} · res(D, P)`，
  用于把曲线侧的特征换成 L 级数侧的 `χ_D(P) = η(res(D, P))`。

这是把 Bombieri 幂和界（仿射点数）与 Dirichlet 系数（`χ_D`）连接起来的
最后一块拼图。
-/

namespace FormalDerivativeRiemann

open Polynomial IntermediateField
open scoped BigOperators

variable {k : Type*} [Field k] [PerfectField k] [Fintype k] [DecidableEq k]
variable {K : Type*} [Field K] [Algebra k K] [FiniteDimensional k K]

/-- **一般多项式的范数—结式恒等式**：`Norm_{K/k}(D(x)) = res(minpoly x, D)^{n/d}`。 -/
theorem norm_aeval_eq_resultant_pow (n : ℕ) (hfin : Module.finrank k K = n)
    (D : k[X]) (x : K) :
    Algebra.norm k (Polynomial.aeval x D)
      = (minpoly k x).resultant D ^ (n / (minpoly k x).natDegree) := by
  classical
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hdl : Module.finrank k (k⟮x⟯) = (minpoly k x).natDegree :=
    IntermediateField.adjoin.finrank hx
  have htower : Module.finrank k (k⟮x⟯) * Module.finrank (k⟮x⟯) K = Module.finrank k K :=
    Module.finrank_mul_finrank k (k⟮x⟯) K
  have hm : Module.finrank (k⟮x⟯) K = n / (minpoly k x).natDegree := by
    have hdpos : (minpoly k x).natDegree ≠ 0 := (minpoly.natDegree_pos hx).ne'
    rw [hdl, hfin] at htower
    exact Nat.eq_div_of_mul_eq_right hdpos htower
  have hst : Polynomial.aeval x D
      = algebraMap (k⟮x⟯) K
          (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k x) D) := by
    have h := Polynomial.aeval_algebraMap_apply (B := K)
      (x := IntermediateField.AdjoinSimple.gen k x) (p := D)
    rw [IntermediateField.AdjoinSimple.algebraMap_gen k x] at h
    exact h
  rw [hst, ← Algebra.norm_norm (R := k) (S := k⟮x⟯) (A := K), Algebra.norm_algebraMap,
    map_pow, hm]
  congr 1
  have hE := norm_aeval_gen_eq_resultant (x := x) (E := AlgebraicClosure k) hx D
  exact (FaithfulSMul.algebraMap_injective k (AlgebraicClosure k)) hE

/-- 结式的交换恒等式（默认次数参数）。 -/
theorem resultant_reciprocity (P D : k[X]) :
    P.resultant D = (-1) ^ (P.natDegree * D.natDegree) * D.resultant P :=
  Polynomial.resultant_comm P D P.natDegree D.natDegree

/-- 二次特征读幂：`η(z^m) = η(z)^m`。 -/
theorem quadraticChar_pow_apply (hk : ringChar k ≠ 2) (z : k) (m : ℕ) :
    quadraticChar k (z ^ m) = quadraticChar k z ^ m := by
  induction m with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, pow_succ,
        show quadraticChar k (z ^ j * z) = quadraticChar k (z ^ j) * quadraticChar k z from
          (quadraticChar k).map_mul _ _,
        ih]

/-- **逐元素特征读数（一般模）**：`η_K(D(x)) = η_k(res(minpoly x, D))^{n/d}`。 -/
theorem quadraticChar_aeval_eq_resultant [Fintype K] [DecidableEq K] (hk : ringChar k ≠ 2)
    (n : ℕ) (hn : 1 ≤ n)
    (hcard : Fintype.card K = Fintype.card k ^ n) (hfin : Module.finrank k K = n)
    (D : k[X]) (x : K) :
    quadraticChar K (Polynomial.aeval x D)
      = quadraticChar k ((minpoly k x).resultant D) ^ (n / (minpoly k x).natDegree) := by
  classical
  rw [quadraticChar_norm hk n hn hcard, norm_aeval_eq_resultant_pow n hfin D x,
    quadraticChar_pow_apply hk]

end FormalDerivativeRiemann
