import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import FormalDerivativeSchanuel.SixExponentials.InterpolationMVT

/-!
# 六指数定理：指数函数的插值系数上界

第十五个逻辑块：对 `f(t) = exp(a t)`，

`iteratedDeriv k f x = a^k * exp(a x)`，

因此当 `|a| ≤ L`、`|x| ≤ T` 时 `|f^{(k)}(x)| ≤ L^k * exp(L T)`。
代入插值中值定理，得到 Lagrange 插值多项式第 `k` 个系数的定量上界：

`|p.coeff k| ≤ L^k * exp(L T) / k!`。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- `exp(a t)` 的 `k` 阶导数。 -/
theorem iteratedDeriv_exp_mul (a : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => Real.exp (a * t)) x =
      a ^ k * Real.exp (a * x) := by
  rw [iteratedDeriv_comp_const_mul (f := Real.exp) (n := k) Real.contDiff_exp a]
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp k]

/-- 指数函数迭代导数的界。 -/
theorem abs_iteratedDeriv_exp_mul_le {a L T x : ℝ} (hL : |a| ≤ L) (_hT : 0 ≤ T)
    (hx : |x| ≤ T) (k : ℕ) :
    |iteratedDeriv k (fun t : ℝ => Real.exp (a * t)) x| ≤
      L ^ k * Real.exp (L * T) := by
  rw [iteratedDeriv_exp_mul]
  have hL0 : 0 ≤ L := (abs_nonneg a).trans hL
  have hax : a * x ≤ L * T := by
    calc
      a * x ≤ |a * x| := le_abs_self _
      _ = |a| * |x| := abs_mul _ _
      _ ≤ L * T := mul_le_mul hL hx (abs_nonneg _) hL0
  rw [abs_mul, abs_pow]
  have hexp : |Real.exp (a * x)| = Real.exp (a * x) := abs_of_pos (Real.exp_pos _)
  rw [hexp]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg a) hL k) (Real.exp_le_exp.mpr hax)
    (Real.exp_pos _).le (pow_nonneg hL0 k)

/-- 指数函数插值多项式系数的定量上界。 -/
theorem abs_interpolate_coeff_exp_le {k : ℕ} {a L T : ℝ} (hL : |a| ≤ L)
    (hT : 0 ≤ T) {t : Fin (k + 1) → ℝ} (ht : StrictMono t)
    (htT : ∀ i, |t i| ≤ T) :
    |(Lagrange.interpolate Finset.univ t (fun i => Real.exp (a * t i))).coeff k| ≤
      L ^ k * Real.exp (L * T) / (Nat.factorial k : ℝ) := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_iteratedDeriv_eq_factorial_mul_interpolate_coeff
      (k := k) (f := fun t : ℝ => Real.exp (a * t)) (by fun_prop) ht
  have hξ_abs : |ξ| ≤ T := by
    rw [abs_le]
    constructor
    · have h1 : t 0 ≤ ξ := hξ_mem.1
      have h2 : -T ≤ t 0 := (abs_le.mp (htT 0)).1
      linarith
    · have h1 : ξ ≤ t (Fin.last k) := hξ_mem.2
      have h2 : t (Fin.last k) ≤ T := (abs_le.mp (htT (Fin.last k))).2
      linarith
  have hbound := abs_iteratedDeriv_exp_mul_le hL hT hξ_abs k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hkey : (Nat.factorial k : ℝ) *
      |(Lagrange.interpolate Finset.univ t (fun i => Real.exp (a * t i))).coeff k| ≤
      L ^ k * Real.exp (L * T) := by
    calc
      (Nat.factorial k : ℝ) *
          |(Lagrange.interpolate Finset.univ t (fun i => Real.exp (a * t i))).coeff k|
          = |(Nat.factorial k : ℝ) *
              (Lagrange.interpolate Finset.univ t (fun i => Real.exp (a * t i))).coeff k| := by
            rw [abs_mul, abs_of_nonneg (le_of_lt hfac_pos)]
      _ = |iteratedDeriv k (fun t : ℝ => Real.exp (a * t)) ξ| := by rw [hξ_eq]
      _ ≤ L ^ k * Real.exp (L * T) := hbound
  rw [le_div_iff₀ hfac_pos]
  calc
    |(Lagrange.interpolate Finset.univ t (fun i => Real.exp (a * t i))).coeff k| *
        (Nat.factorial k : ℝ)
        = (Nat.factorial k : ℝ) *
            |(Lagrange.interpolate Finset.univ t (fun i => Real.exp (a * t i))).coeff k| := by
          ring
    _ ≤ L ^ k * Real.exp (L * T) := hkey

end SixExponentials
end FormalDerivativeSchanuel
