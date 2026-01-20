import FormalDerivativeSchanuel.Positive.CarlitzEvalGenFuncEq
import FormalDerivativeSchanuel.Positive.CarlitzEvalGSmul

/-!
# 一般素数幂 `q = p^f` 的 Carlitz 模多项式与指数交织（25 号 · 「验收按所有 q」）

把 `q = 2` 的 `CarlitzModulePoly` 推广到一般有限域 `F`（`q = #F = p^f`）：

* `C_θ(X) = θX + X^q`，`C_{θ^n}` 为复合迭代，`C_A = Σ a_n C_{θ^n}`（`A ∈ F[θ]`）；
* 函数方程迭代 `e_C(θ^n·z) = C_{θ^n}(e_C z)`；
* `F`-缩放 `e_C(c·w) = c·e_C(w)`；
* 解析交织 `e_C(A(θ)·z) = C_A(e_C z)`（对一切 `z ∈ k∞`）。

这是 `q = 2` 二元实例的「所有 q」版本的第一步。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Polynomial

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- Carlitz 模多项式 `C_θ(X) = θX + X^q`（`q = #F`）。 -/
noncomputable def carlitzThetaPolyG : Polynomial (LaurentSeries F) :=
  Polynomial.C (thetaG F) * Polynomial.X + Polynomial.X ^ Fintype.card F

/-- `C_θ` 的 `n` 次复合迭代 `C_{θ^n}`。 -/
noncomputable def carlitzThetaIterG : ℕ → Polynomial (LaurentSeries F)
  | 0 => Polynomial.X
  | n + 1 => (carlitzThetaPolyG F).comp (carlitzThetaIterG n)

/-- Carlitz 模多项式 `C_A = Σ_n a_n·C_{θ^n}`（`A ∈ F[θ]`）。 -/
noncomputable def carlitzPolyG (A : Polynomial F) : Polynomial (LaurentSeries F) :=
  A.sum fun n a => Polynomial.C (algebraMap F (LaurentSeries F) a) * carlitzThetaIterG F n

@[simp]
theorem carlitzThetaIterG_zero : carlitzThetaIterG F 0 = Polynomial.X := rfl

theorem carlitzThetaIterG_succ (n : ℕ) :
    carlitzThetaIterG F (n + 1) = (carlitzThetaPolyG F).comp (carlitzThetaIterG F n) := rfl

/-- `C_θ` 的点值：`θx + x^q`。 -/
theorem carlitzThetaPolyG_eval (x : LaurentSeries F) :
    (carlitzThetaPolyG F).eval x = thetaG F * x + x ^ Fintype.card F := by
  simp [carlitzThetaPolyG]

/-! ## 函数方程迭代 -/

/-- **函数方程迭代**：`e_C(θ^n·z) = C_{θ^n}(e_C z)`。 -/
theorem expCarlitzEvalG_thetaG_pow_mul (hcard : Fintype.card F = p ^ f)
    (n : ℕ) (z : LaurentSeries F) :
    expCarlitzEvalG F (thetaG F ^ n * z)
      = (carlitzThetaIterG F n).eval (expCarlitzEvalG F z) := by
  induction n with
  | zero => simp [carlitzThetaIterG]
  | succ n ih =>
      rw [pow_succ', mul_assoc, expCarlitzEvalG_thetaG_mul F p f hcard, ih,
        carlitzThetaIterG_succ, Polynomial.eval_comp, carlitzThetaPolyG_eval]

/-! ## `C_A` 的加性与单项式形式 -/

@[simp]
theorem carlitzPolyG_zero : carlitzPolyG F 0 = 0 := by
  simp [carlitzPolyG]

/-- **`C_A` 对加法线性**。 -/
theorem carlitzPolyG_add (A B : Polynomial F) :
    carlitzPolyG F (A + B) = carlitzPolyG F A + carlitzPolyG F B := by
  rw [carlitzPolyG, carlitzPolyG, carlitzPolyG]
  exact Polynomial.sum_add_index A B
    (fun n a => Polynomial.C (algebraMap F (LaurentSeries F) a) * carlitzThetaIterG F n)
    (fun n => by simp) (fun n a b => by simp [map_add, add_mul])

/-- **单项式的 `C_A`**：`C_{aθ^n} = a·C_{θ^n}`。 -/
theorem carlitzPolyG_monomial (n : ℕ) (a : F) :
    carlitzPolyG F (Polynomial.monomial n a)
      = Polynomial.C (algebraMap F (LaurentSeries F) a) * carlitzThetaIterG F n := by
  rw [carlitzPolyG, Polynomial.sum_monomial_index]
  simp

/-! ## 指数交织 -/

/-- **解析交织**：`e_C(A(θ)·z) = C_A(e_C(z))`。 -/
theorem expCarlitzEvalG_aeval_mul (hcard : Fintype.card F = p ^ f)
    (A : Polynomial F) (z : LaurentSeries F) :
    expCarlitzEvalG F (Polynomial.aeval (thetaG F) A * z)
      = (carlitzPolyG F A).eval (expCarlitzEvalG F z) := by
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
      rw [Polynomial.aeval_add, add_mul, expCarlitzEvalG_add F p f hcard, hA, hB,
        carlitzPolyG_add, Polynomial.eval_add]
  | monomial n a =>
      rw [Polynomial.aeval_monomial, carlitzPolyG_monomial]
      rw [show algebraMap F (LaurentSeries F) a * thetaG F ^ n * z
          = algebraMap F (LaurentSeries F) a * (thetaG F ^ n * z) from by ring]
      rw [expCarlitzEvalG_smul, expCarlitzEvalG_thetaG_pow_mul F p f hcard]
      simp [Polynomial.eval_mul]

end OmegaGen
end Positive
end FormalDerivativeSchanuel
