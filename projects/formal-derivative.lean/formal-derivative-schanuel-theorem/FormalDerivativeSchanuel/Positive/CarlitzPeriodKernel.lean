import FormalDerivativeSchanuel.Positive.CarlitzEvalFuncEq

/-!
# 周期生成元与 `A`-格结构（25 号 · 第 3 步·周期识别接口，q = 2）

蓝图第 3 步要求"核对 Carlitz 指数的周期生成元与 `Ω(θ)` 的倒数在同一归一化下一致"。
本块把这一核对形式化为：

* `carlitzLattice := { p(θ)·π̃ | p ∈ F₂[θ] }`——由 `π̃ = 1/Ω(θ)` 生成的 `A`-格；
* 周期识别输入 `PeriodIdentification : e_C(π̃) = 0`（已在前一块登记）下，
  整个 `carlitzLattice` 落在 `e_C` 的核中，即 `π̃` 确实是 `e_C` 的周期且其 `A`-倍数都是；
* 无条件：`carlitzLattice` 对加法与 `θ`-乘法封闭（`F₂[θ]`-子模），
  故核包含一个与 `A` 同构的格。

`PeriodIdentification` 是 Carlitz–Wade 的经典定理。其无条件证明需要把 `e_C` 实现为
格 `π̃A` 的指数函数（整函数、Weierstrass 乘积展开），按 25 号"第一版允许有文献依据的
外部数学输入"登记为 `def : Prop`，本文件只做条件性证明，不含 `sorry`/`axiom`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

/-! ## `F₂`-系数的缩放 -/

/-- `ZMod 2` 的元素只有 `0` 与 `1`。 -/
theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have h2 : a.val = 0 ∨ a.val = 1 := by omega
  rcases h2 with h0 | h1
  · left
    rw [← ZMod.natCast_zmod_val a, h0]
    norm_num
  · right
    rw [← ZMod.natCast_zmod_val a, h1]
    norm_num

/-- **`F₂`-缩放保持核**：`e_C(c·w) = 0`（`c ∈ F₂`，`e_C(w) = 0`）。 -/
theorem expCarlitzEval_zmod_two_mul_eq_zero (c : ZMod 2) {w : KInf}
    (hw : expCarlitzEval w = 0) :
    expCarlitzEval (algebraMap (ZMod 2) KInf c * w) = 0 := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · rw [map_zero, zero_mul, expCarlitzEval_zero]
  · rw [map_one, one_mul]
    exact hw

/-! ## 核对多项式乘法封闭 -/

/-- **核对 `F₂[θ]`-乘法封闭**：`e_C(z) = 0 → e_C(p(θ)·z) = 0`。

由 `e_C` 的 `F₂`-线性、`θ`-乘法封闭（函数方程）与 `p` 的单项式分解归纳得到。 -/
theorem expCarlitzEval_aeval_mul_eq_zero (p : Polynomial (ZMod 2)) {z : KInf}
    (hz : expCarlitzEval z = 0) :
    expCarlitzEval (Polynomial.aeval thetaInf p * z) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.aeval_add, add_mul]
      exact expCarlitzEval_add_eq_zero hp hq
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      rw [show algebraMap (ZMod 2) KInf a * thetaInf ^ n * z
          = algebraMap (ZMod 2) KInf a * (thetaInf ^ n * z) from by ring]
      exact expCarlitzEval_zmod_two_mul_eq_zero a
        (expCarlitzEval_thetaInf_pow_mul_eq_zero n hz)

/-! ## Carlitz 周期格 -/

/-- **Carlitz 周期格**：由 `π̃ = 1/Ω(θ)` 在 `F₂[θ]` 上生成的 `A`-格 `π̃·F₂[θ] ⊂ k∞`。 -/
def carlitzLattice : Set KInf :=
  {x | ∃ p : Polynomial (ZMod 2), x = Polynomial.aeval thetaInf p * carlitzPeriod}

/-- 格元素代入核：`x ∈ carlitzLattice → e_C(x) = 0`（周期识别输入下）。 -/
theorem carlitzLattice_mem_ker (h : PeriodIdentification) :
    ∀ x ∈ carlitzLattice, expCarlitzEval x = 0 := by
  rintro x ⟨p, rfl⟩
  exact expCarlitzEval_aeval_mul_eq_zero p h

/-- 周期格对加法封闭。 -/
theorem carlitzLattice_add {x y : KInf} (hx : x ∈ carlitzLattice)
    (hy : y ∈ carlitzLattice) : x + y ∈ carlitzLattice := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  refine ⟨p + q, ?_⟩
  rw [Polynomial.aeval_add, add_mul]

/-- 周期格对 `θ`-乘法封闭。 -/
theorem carlitzLattice_theta_mul {x : KInf} (hx : x ∈ carlitzLattice) :
    thetaInf * x ∈ carlitzLattice := by
  obtain ⟨p, rfl⟩ := hx
  refine ⟨p * Polynomial.X, ?_⟩
  rw [Polynomial.aeval_mul, Polynomial.aeval_X]
  ring

end Omega
end Positive
end FormalDerivativeSchanuel
