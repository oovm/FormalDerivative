import FormalDerivativeSchanuel.Positive.CarlitzPeriodIdentify

/-!
# Carlitz 模多项式与指数交织（25 号 · 第 3 步·二元实例，q = 2）

对 `A ∈ F₂[θ]` 定义 Carlitz 模多项式 `C_A ∈ k∞[X]`：

* `C_θ(X) = θX + X²`；
* `C_{θ^n} = C_θ^{∘ n}`（复合迭代）；
* `C_A = Σ_n a_n·C_{θ^n}`（`A = Σ a_n θ^n`）。

本块证明 **解析交织**

`e_C(A(θ)·z) = C_A(e_C(z))`（对一切 `z ∈ k∞`），

其中 `e_C` 在 `k∞` 上处处收敛（已证）。证明分三步：

1. 函数方程迭代：`e_C(θ^n·z) = C_{θ^n}(e_C z)`；
2. `F₂`-缩放：`e_C(c·w) = c·e_C(w)`（`c ∈ F₂`）；
3. 对 `A` 的单项式分解用 `e_C` 的加性。

这是下一步证明 `λ₁, λ₂` 在 `k = F₂(θ)` 上线性无关的核心工具：
先把 `A λ₁ + B λ₂ = 0` 变成 `C_A(1/θ) = C_B(1/(θ+1))`，
再比较 `θ = 0` 处的极点。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Polynomial

/-- Carlitz 模多项式 `C_θ(X) = θX + X²`。 -/
noncomputable def carlitzThetaPoly : Polynomial KInf :=
  Polynomial.C thetaInf * Polynomial.X + Polynomial.X ^ 2

/-- `C_θ` 的 `n` 次复合迭代 `C_{θ^n}`（`C_{θ^{n+1}} = C_θ ∘ C_{θ^n}`）。 -/
noncomputable def carlitzThetaIter : ℕ → Polynomial KInf
  | 0 => Polynomial.X
  | n + 1 => carlitzThetaPoly.comp (carlitzThetaIter n)

/-- Carlitz 模多项式 `C_A`（`A ∈ F₂[θ]`）：`C_A = Σ_n a_n·C_{θ^n}`。 -/
noncomputable def carlitzPoly (A : Polynomial (ZMod 2)) : Polynomial KInf :=
  A.sum fun n a => Polynomial.C (algebraMap (ZMod 2) KInf a) * carlitzThetaIter n

@[simp]
theorem carlitzThetaIter_zero : carlitzThetaIter 0 = Polynomial.X := rfl

theorem carlitzThetaIter_succ (n : ℕ) :
    carlitzThetaIter (n + 1) = carlitzThetaPoly.comp (carlitzThetaIter n) := rfl

/-- `C_θ` 的点值：`θx + x²`。 -/
theorem carlitzThetaPoly_eval (x : KInf) :
    carlitzThetaPoly.eval x = thetaInf * x + x ^ 2 := by
  simp [carlitzThetaPoly]

/-! ## 函数方程迭代 -/

/-- **函数方程迭代**：`e_C(θ^n·z) = C_{θ^n}(e_C z)`。 -/
theorem expCarlitzEval_theta_pow_mul (n : ℕ) (z : KInf) :
    expCarlitzEval (thetaInf ^ n * z)
      = (carlitzThetaIter n).eval (expCarlitzEval z) := by
  induction n with
  | zero => simp [carlitzThetaIter]
  | succ n ih =>
      rw [pow_succ', mul_assoc, expCarlitzEval_thetaInf_mul, ih, carlitzThetaIter_succ,
        Polynomial.eval_comp, carlitzThetaPoly_eval]

/-- **`F₂`-缩放**：`e_C(c·w) = c·e_C(w)`（`c ∈ F₂`）。 -/
theorem expCarlitzEval_algebraMap_mul (c : ZMod 2) (w : KInf) :
    expCarlitzEval (algebraMap (ZMod 2) KInf c * w)
      = algebraMap (ZMod 2) KInf c * expCarlitzEval w := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · simp [expCarlitzEval_zero]
  · simp

/-! ## `C_A` 的加性与单项式形式 -/

@[simp]
theorem carlitzPoly_zero : carlitzPoly 0 = 0 := by
  simp [carlitzPoly]

/-- **`C_A` 对加法线性**。 -/
theorem carlitzPoly_add (A B : Polynomial (ZMod 2)) :
    carlitzPoly (A + B) = carlitzPoly A + carlitzPoly B := by
  rw [carlitzPoly, carlitzPoly, carlitzPoly]
  exact Polynomial.sum_add_index A B
    (fun n a => Polynomial.C (algebraMap (ZMod 2) KInf a) * carlitzThetaIter n)
    (fun n => by simp) (fun n a b => by simp [map_add, add_mul])

/-- **单项式的 `C_A`**：`C_{aθ^n} = a·C_{θ^n}`。 -/
theorem carlitzPoly_monomial (n : ℕ) (a : ZMod 2) :
    carlitzPoly (Polynomial.monomial n a)
      = Polynomial.C (algebraMap (ZMod 2) KInf a) * carlitzThetaIter n := by
  rw [carlitzPoly, Polynomial.sum_monomial_index]
  simp

/-! ## 指数交织 -/

/-- **解析交织**：`e_C(A(θ)·z) = C_A(e_C(z))`。 -/
theorem expCarlitzEval_aeval_mul (A : Polynomial (ZMod 2)) (z : KInf) :
    expCarlitzEval (Polynomial.aeval thetaInf A * z)
      = (carlitzPoly A).eval (expCarlitzEval z) := by
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
      rw [Polynomial.aeval_add, add_mul, expCarlitzEval_add, hA, hB, carlitzPoly_add,
        Polynomial.eval_add]
  | monomial n a =>
      rw [Polynomial.aeval_monomial, carlitzPoly_monomial]
      rw [show algebraMap (ZMod 2) KInf a * thetaInf ^ n * z
          = algebraMap (ZMod 2) KInf a * (thetaInf ^ n * z) from by ring]
      rw [expCarlitzEval_algebraMap_mul, expCarlitzEval_theta_pow_mul]
      simp [Polynomial.eval_mul]

end Omega
end Positive
end FormalDerivativeSchanuel
