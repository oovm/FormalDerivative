import FormalDerivativeFermat.Counterexamples.OtherFields
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# 有理函数域上的费马反例

`polynomial_fermat_no_nonconstant` 要求 `A, B, C` 互素。去掉互素条件后，
任何常数解都可以整体乘以一个非零有理函数，得到非平凡解。

特别地，`ℂ(t)`、`ℝ(t)` 上常数解存在，所以域版本的费马方程失败。
Mason–Stothers 排除的是互素多项式解，而不是域中的全部解；
这正是多项式定理中“互素”假设不可去掉的原因。
-/

namespace FormalDerivative

open scoped RatFunc

variable {K : Type*} [Field K]

/-- `RatFunc.X` 不是常数。 -/
theorem ratFunc_X_not_const :
    ¬ ∃ c : K, (RatFunc.X : K⟮X⟯) = RatFunc.C c := by
  rw [RatFunc.eq_C_iff]
  simp [RatFunc.num_X, RatFunc.denom_X]

/-- 非零常数乘以 `X` 不是常数。 -/
theorem ratFunc_C_mul_X_not_const {a : K} (ha : a ≠ 0) :
    ¬ ∃ c : K, (RatFunc.C a * RatFunc.X : K⟮X⟯) = RatFunc.C c := by
  rintro ⟨c, hc⟩
  apply ratFunc_X_not_const (K := K)
  refine ⟨a⁻¹ * c, ?_⟩
  have h := congrArg (fun f => RatFunc.C a⁻¹ * f) hc
  have hleft : RatFunc.C a⁻¹ * (RatFunc.C a * RatFunc.X) = RatFunc.X := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have hright : RatFunc.C a⁻¹ * RatFunc.C c = RatFunc.C (a⁻¹ * c) := by
    rw [← map_mul]
  rw [hleft, hright] at h
  exact h

/-- 常数解整体乘以 `X`，得到有理函数域上的解。 -/
theorem ratFunc_fermat_solvable_scaled {n : ℕ} {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a ^ n + b ^ n = c ^ n) :
    ∃ x y z : K⟮X⟯, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  refine ⟨RatFunc.C a * RatFunc.X, RatFunc.C b * RatFunc.X, RatFunc.C c * RatFunc.X,
    ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (by simpa using RatFunc.C_injective.ne ha) RatFunc.X_ne_zero
  · exact mul_ne_zero (by simpa using RatFunc.C_injective.ne hb) RatFunc.X_ne_zero
  · exact mul_ne_zero (by simpa using RatFunc.C_injective.ne hc) RatFunc.X_ne_zero
  · rw [mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow,
      ← add_mul, ← map_add, h]

/-- `ℂ(t)` 上费马方程有解，因此域版本不成立。 -/
theorem complexRatFunc_fermat_solvable {n : ℕ} (hn : n ≠ 0) :
    ∃ x y z : ℂ⟮X⟯, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := complex_fermat_solvable hn
  exact ratFunc_fermat_solvable_scaled ha hb hc h

/-- `ℝ(t)` 上费马方程有解，因此域版本不成立。 -/
theorem realRatFunc_fermat_solvable {n : ℕ} (hn : n ≠ 0) :
    ∃ x y z : ℝ⟮X⟯, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := real_fermat_solvable hn
  exact ratFunc_fermat_solvable_scaled ha hb hc h

end FormalDerivative
