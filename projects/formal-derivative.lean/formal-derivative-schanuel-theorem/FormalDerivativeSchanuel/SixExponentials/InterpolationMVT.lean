import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import FormalDerivativeSchanuel.SixExponentials.IteratedRolle
import FormalDerivativeSchanuel.SixExponentials.PolynomialDeriv

/-!
# 六指数定理：插值多项式的差商中值定理

第十四个逻辑块：设 `f` 有 `k` 阶连续导数，`t 0 < ⋯ < t k` 是实节点，
`p` 是在这些节点上插值 `f` 的 Lagrange 插值多项式。则存在
`ξ ∈ [t 0, t k]` 使

`f^{(k)}(ξ) = k! * p.coeff k`。

即插值多项式的第 `k` 阶系数等于某点的 `k` 阶导数除以 `k!`。
证明用迭代 Rolle 定理作用于插值误差 `f - p`。
-/

open Polynomial

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 插值多项式首项系数的中值定理。 -/
theorem exists_iteratedDeriv_eq_factorial_mul_interpolate_coeff
    {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    {t : Fin (k + 1) → ℝ} (ht : StrictMono t) :
    ∃ ξ ∈ Set.Icc (t 0) (t (Fin.last k)),
      iteratedDeriv k f ξ =
        (Nat.factorial k : ℝ) *
          (Lagrange.interpolate Finset.univ t (fun i => f (t i))).coeff k := by
  classical
  set p : ℝ[X] := Lagrange.interpolate Finset.univ t (fun i => f (t i)) with hp
  have hvs : Set.InjOn t (Finset.univ : Finset (Fin (k + 1))) := ht.injective.injOn
  have hpdeg : p.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    rw [hp]
    simpa using Lagrange.degree_interpolate_lt (s := Finset.univ) (v := t)
      (r := fun i => f (t i)) hvs
  have hpnat : p.natDegree ≤ k := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hle : ((k + 1 : ℕ) : WithBot ℕ) ≤ (N : WithBot ℕ) := by
      exact_mod_cast Nat.succ_le_of_lt hN
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hpdeg hle)
  have hcont : ContDiff ℝ k (fun x : ℝ => p.eval x) := by
    simpa using Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) p k
  have hg : ContDiff ℝ k (fun x : ℝ => f x - p.eval x) := hf.sub hcont
  have hroot : ∀ i, (fun x : ℝ => f x - p.eval x) (t i) = 0 := by
    intro i
    have h := Lagrange.eval_interpolate_at_node (s := Finset.univ) (v := t)
      (r := fun i => f (t i)) hvs (Finset.mem_univ i)
    rw [← hp] at h
    exact sub_eq_zero.mpr h.symm
  obtain ⟨ξ, hξ_mem, hξ⟩ :=
    exists_iteratedDeriv_eq_zero_of_roots k (fun i => t i) hg ht hroot
  refine ⟨ξ, hξ_mem, ?_⟩
  have hsplit : iteratedDeriv k (fun x : ℝ => f x - p.eval x) ξ =
      iteratedDeriv k f ξ - iteratedDeriv k (fun x : ℝ => p.eval x) ξ :=
    iteratedDeriv_sub hf.contDiffAt hcont.contDiffAt
  have hpoly := iteratedDeriv_polynomial_eval_of_natDegree_le hpnat ξ
  have hzero : iteratedDeriv k f ξ - (Nat.factorial k : ℝ) * p.coeff k = 0 := by
    rw [← hpoly, ← hsplit]
    exact hξ
  exact sub_eq_zero.mp hzero

end SixExponentials
end FormalDerivativeSchanuel
