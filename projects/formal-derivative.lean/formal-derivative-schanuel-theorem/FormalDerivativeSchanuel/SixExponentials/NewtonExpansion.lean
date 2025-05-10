import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Basic.Real.Basic
import FormalDerivativeSchanuel.SixExponentials.NewtonBasis
import FormalDerivativeSchanuel.SixExponentials.ExpInterpolation

/-!
# 六指数定理：Newton 插值展开

第十七个逻辑块：对严格递增实节点序列 `u : ℕ → ℝ` 与函数 `g`，令

`p_m` 为 `g` 在节点 `u_0,…,u_m` 上的 Lagrange 插值多项式，
`c_m` 为 Newton 差商系数，`N_m` 为 Newton 基多项式。

本块证明：

* 嵌套恒等式 `p_{m+1} = p_m + c_{m+1} N_{m+1}`；
* Newton 展开 `p_m = ∑_{k≤m} c_k N_k`；
* 系数恒等式 `c_m = p_m.coeff m`；
* 节点取值 `p_m(u_n) = g(u_n)`（`n ≤ m`）。

这些是把行列式 `det(exp(a_m u_n))` 分解为
「差商矩阵 × Newton 基矩阵」的代数基础。
-/

open Polynomial
open Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- `g` 在节点 `u_0,…,u_m` 上的 Lagrange 插值多项式。 -/
noncomputable def prefixInterp (u : ℕ → ℝ) (g : ℝ → ℝ) (m : ℕ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i : Fin (m + 1) => u i) (fun i => g (u i))

/-- Newton 差商系数：`c_0 = g(u_0)`，
`c_{m+1} = (g(u_{m+1}) - p_m(u_{m+1})) / N_{m+1}(u_{m+1})`。 -/
noncomputable def newtonCoeff (u : ℕ → ℝ) (g : ℝ → ℝ) : ℕ → ℝ
  | 0 => g (u 0)
  | m + 1 =>
      (g (u (m + 1)) - (prefixInterp u g m).eval (u (m + 1))) /
        (newtonPoly u (m + 1)).eval (u (m + 1))

/-- Newton 基多项式在 `k = 0` 时为 `1`。 -/
theorem newtonPoly_zero (u : ℕ → ℝ) : newtonPoly u 0 = 1 := by
  simp [newtonPoly]

/-- 插值多项式的次数严格小于节点数。 -/
theorem prefixInterp_degree_lt (u : ℕ → ℝ) (hu : StrictMono u) (g : ℝ → ℝ) (m : ℕ) :
    (prefixInterp u g m).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
  rw [prefixInterp]
  refine (Lagrange.degree_interpolate_lt (s := Finset.univ)
    (v := fun i : Fin (m + 1) => u i) (r := fun i => g (u i)) ?_).trans_eq ?_
  · intro x _ y _ hxy
    exact Fin.ext (hu.injective hxy)
  · simp

/-- `p_0 = C (g(u_0))`。 -/
theorem prefixInterp_zero (u : ℕ → ℝ) (hu : StrictMono u) (g : ℝ → ℝ) :
    prefixInterp u g 0 = Polynomial.C (g (u 0)) := by
  rw [prefixInterp,
    Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ)
      (v := fun i : Fin (0 + 1) => u i) (r := fun i => g (u i)) (f := Polynomial.C (g (u 0)))]
  · intro x _ y _ hxy
    exact Fin.ext (hu.injective hxy)
  · have h : (Polynomial.C (g (u 0))).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
    calc
      (Polynomial.C (g (u 0))).degree ≤ (0 : WithBot ℕ) := h
      _ < ((0 + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.zero_lt_one
  · intro i _
    rw [Polynomial.eval_C]
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi]
    rfl

/-- Newton 嵌套恒等式。 -/
theorem prefixInterp_succ (u : ℕ → ℝ) (hu : StrictMono u) (g : ℝ → ℝ) (m : ℕ) :
    prefixInterp u g (m + 1) =
      prefixInterp u g m +
        Polynomial.C (newtonCoeff u g (m + 1)) * newtonPoly u (m + 1) := by
  have hvs : Set.InjOn (fun i : Fin (m + 2) => u i) (↑(Finset.univ : Finset (Fin (m + 2)))) := by
    intro x _ y _ hxy
    exact Fin.ext (hu.injective hxy)
  have hp_deg := prefixInterp_degree_lt u hu g m
  have hN_deg : (Polynomial.C (newtonCoeff u g (m + 1)) *
      newtonPoly u (m + 1)).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) := by
    rcases eq_or_ne (newtonCoeff u g (m + 1)) 0 with hc | hc
    · rw [hc, Polynomial.C_0, zero_mul, Polynomial.degree_zero]
      exact bot_le
    · rw [Polynomial.degree_C_mul hc,
        Polynomial.degree_eq_natDegree (newtonPoly_monic u (m + 1)).ne_zero,
        newtonPoly_natDegree]
  have hq_deg : (prefixInterp u g m +
      Polynomial.C (newtonCoeff u g (m + 1)) * newtonPoly u (m + 1)).degree <
      ((Finset.univ : Finset (Fin (m + 2))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact ((Polynomial.degree_add_le _ _).trans (max_le hp_deg.le hN_deg)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self (m + 1))
  have hq_eval : ∀ i ∈ (Finset.univ : Finset (Fin (m + 2))),
      (prefixInterp u g m +
        Polynomial.C (newtonCoeff u g (m + 1)) * newtonPoly u (m + 1)).eval (u i) =
      g (u i) := by
    intro i _
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    by_cases hi : (i : ℕ) ≤ m
    · have hp : (prefixInterp u g m).eval (u i) = g (u i) := by
        have hvs' : Set.InjOn (fun j : Fin (m + 1) => u j) (↑(Finset.univ : Finset (Fin (m + 1)))) := by
          intro x _ y _ hxy
          exact Fin.ext (hu.injective hxy)
        have hmem : (⟨(i : ℕ), Nat.lt_succ_of_le hi⟩ : Fin (m + 1)) ∈ Finset.univ :=
          Finset.mem_univ _
        have h := Lagrange.eval_interpolate_at_node (s := Finset.univ)
          (v := fun j : Fin (m + 1) => u j) (r := fun j => g (u j)) hvs' hmem
        simpa [prefixInterp] using h
      have hN : (newtonPoly u (m + 1)).eval (u i) = 0 :=
        newtonPoly_eval_of_lt (by omega : (i : ℕ) < m + 1)
      rw [hp, hN, mul_zero, add_zero]
    · have hlast : (i : ℕ) = m + 1 := by omega
      have hui : u i = u (m + 1) := by rw [hlast]
      rw [hui]
      have hNne : (newtonPoly u (m + 1)).eval (u (m + 1)) ≠ 0 :=
        newtonPoly_eval_self_ne_zero hu (m + 1)
      show (prefixInterp u g m).eval (u (m + 1)) +
          newtonCoeff u g (m + 1) * (newtonPoly u (m + 1)).eval (u (m + 1)) = g (u (m + 1))
      rw [newtonCoeff]
      rw [div_mul_cancel₀ _ hNne]
      ring
  exact (Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ)
    (v := fun i : Fin (m + 2) => u i) (r := fun i => g (u i))
    (f := prefixInterp u g m +
      Polynomial.C (newtonCoeff u g (m + 1)) * newtonPoly u (m + 1)) hvs hq_deg hq_eval).symm

/-- 差商系数等于插值多项式的对应系数。 -/
theorem prefixInterp_coeff_eq_newtonCoeff (u : ℕ → ℝ) (hu : StrictMono u) (g : ℝ → ℝ) (m : ℕ) :
    (prefixInterp u g m).coeff m = newtonCoeff u g m := by
  cases m with
  | zero =>
      rw [prefixInterp_zero u hu g]
      simp [newtonCoeff]
  | succ m =>
      rw [prefixInterp_succ u hu g m, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        newtonPoly_coeff_self, mul_one]
      have h0 : (prefixInterp u g m).coeff (m + 1) = 0 := by
        exact Polynomial.coeff_eq_zero_of_degree_lt (prefixInterp_degree_lt u hu g m)
      rw [h0, zero_add]

/-- Newton 展开：`p_m = ∑_{k≤m} c_k N_k`。 -/
theorem prefixInterp_eq_sum_newton (u : ℕ → ℝ) (hu : StrictMono u) (g : ℝ → ℝ) (m : ℕ) :
    prefixInterp u g m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (newtonCoeff u g k) * newtonPoly u k := by
  induction m with
  | zero =>
      rw [prefixInterp_zero u hu g, Finset.sum_range_one]
      simp [newtonCoeff, newtonPoly_zero]
  | succ m ih =>
      rw [prefixInterp_succ u hu g m, ih]
      conv_rhs => rw [Finset.sum_range_succ]

/-- 插值多项式在已有节点处的取值。 -/
theorem prefixInterp_eval (u : ℕ → ℝ) (hu : StrictMono u) (g : ℝ → ℝ)
    {n m : ℕ} (hn : n ≤ m) :
    (prefixInterp u g m).eval (u n) = g (u n) := by
  rw [prefixInterp]
  have hvs : Set.InjOn (fun i : Fin (m + 1) => u i)
      (↑(Finset.univ : Finset (Fin (m + 1)))) := by
    intro x _ y _ hxy
    exact Fin.ext (hu.injective hxy)
  have hmem : (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (m + 1)) ∈ Finset.univ :=
    Finset.mem_univ _
  have h := Lagrange.eval_interpolate_at_node (s := Finset.univ)
    (v := fun i : Fin (m + 1) => u i) (r := fun i => g (u i)) hvs hmem
  simpa using h

/-- 指数函数插值差商的定量上界。 -/
theorem abs_newtonCoeff_exp_le (u : ℕ → ℝ) (hu : StrictMono u) {a L T : ℝ}
    (hL : |a| ≤ L) {k : ℕ} (hT : ∀ j, j ≤ k → |u j| ≤ T) :
    |newtonCoeff u (fun t => Real.exp (a * t)) k| ≤
      L ^ k * Real.exp (L * T) / (Nat.factorial k : ℝ) := by
  rw [← prefixInterp_coeff_eq_newtonCoeff u hu (fun t => Real.exp (a * t)) k]
  exact abs_interpolate_coeff_exp_le hL
    ((abs_nonneg (u 0)).trans (hT 0 (Nat.zero_le k)))
    (fun i j hij => hu hij)
    (fun i => hT i (Nat.lt_succ_iff.mp i.isLt))
end SixExponentials
end FormalDerivativeSchanuel
