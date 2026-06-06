import Mathlib.FieldTheory.RatFunc.Degree

/-!
# 有理函数次数排除正幂差分特征向量

对 \(\sigma\) 保持 `intDegree` 的系数扭转，若 `a ≠ 0` 且 `intDegree a ≠ 0`，
则 `σ x = a^n*x` 在 `n ≠ 0` 时只有零解。这是 Kubota 同权归一化中
`hpos` 的直接算术验证，不需要完美闭包或有理数值阶。
-/

namespace FormalDerivativeSchanuel
namespace Kubota

open RatFunc

variable {K : Type*} [Field K]

/-- 非零有理函数的整数次数乘法公式。 -/
theorem intDegree_pow {a : RatFunc K} (ha : a ≠ 0) (n : ℕ) :
    intDegree (a ^ n) = (n : ℤ) * intDegree a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, intDegree_mul (pow_ne_zero n ha) ha, ih, Nat.cast_succ]
      ring

/-- **次数非零乘子排除正幂特征向量**。 -/
theorem no_eigen_positive_power_of_intDegree
    (σ : RatFunc K →+* RatFunc K)
    (hσ : ∀ x, intDegree (σ x) = intDegree x)
    {a : RatFunc K} (ha : a ≠ 0) (hda : intDegree a ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {x : RatFunc K}
    (hx : σ x = a ^ n * x) : x = 0 := by
  by_contra hx0
  have hpow : a ^ n ≠ 0 := pow_ne_zero n ha
  have he := congrArg intDegree hx
  rw [hσ, intDegree_mul hpow hx0, intDegree_pow ha] at he
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  exact hda (mul_eq_zero.mp (by linarith) |>.resolve_left hn')

/-- `t - θ` 的次数为一，其中 `θ` 是外层有理函数中的常数。 -/
@[simp]
theorem intDegree_X_sub_C (θ : K) :
    intDegree (RatFunc.X - RatFunc.C θ : RatFunc K) = 1 := by
  have hC : (RatFunc.C θ : RatFunc K) = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C θ) := by
    rw [RatFunc.algebraMap_C]
  rw [← RatFunc.algebraMap_X, hC, ← map_sub, intDegree_polynomial]
  simp

/-- `(t-θ)⁻¹` 的次数为 `-1`。 -/
@[simp]
theorem intDegree_inv_X_sub_C (θ : K) :
    intDegree ((RatFunc.X - RatFunc.C θ)⁻¹ : RatFunc K) = -1 := by
  rw [intDegree_inv, intDegree_X_sub_C]

end Kubota
end FormalDerivativeSchanuel
