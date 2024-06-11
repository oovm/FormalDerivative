import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Resultant.Basic

import FormalDerivativeParity.Grading.PolynomialOmega

/-!
# 首一二次多项式的判别式判据

对域 `K`（`2 ≠ 0`）与 `b c : K`，令 `f = T ^ 2 + b T + c`。
`f` 有根当且仅当判别式 `b ^ 2 - 4 c` 是平方；因此 `f` 不可约当且仅当
判别式非平方。

这是 `lambda(f) = (-1) ^ d χ(disc f)` 在 `d = 2` 时的几何入口：
不可约对应非平方，两个线性因子对应平方。一般次数需要 Frobenius
循环型与置换符号，留作后续。
-/

namespace FormalDerivativeParity

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- 首一二次多项式 `T ^ 2 + b T + c`。 -/
noncomputable def quadPoly (b c : K) : K[X] :=
  X ^ 2 + C b * X + C c

/-- 线性多项式 `T - a`。 -/
noncomputable def linearPoly (a : K) : K[X] :=
  X - C a

theorem linearPoly_monic (a : K) : (linearPoly a).Monic := by
  simpa [linearPoly] using monic_X_sub_C a

theorem linearPoly_irreducible (a : K) : Irreducible (linearPoly a) := by
  apply Polynomial.irreducible_of_degree_eq_one
  simpa [linearPoly] using degree_X_sub_C a

theorem quadPoly_monic (b c : K) : (quadPoly b c).Monic := by
  unfold quadPoly
  have hdeg : (C b * X + C c : K[X]).degree < 2 := by
    compute_degree!
  simpa [add_assoc] using monic_X_pow_add hdeg

theorem quadPoly_natDegree (b c : K) : (quadPoly b c).natDegree = 2 := by
  unfold quadPoly
  compute_degree!

theorem quadPoly_degree (b c : K) : (quadPoly b c).degree = 2 := by
  rw [Polynomial.degree_eq_natDegree (quadPoly_monic b c).ne_zero, quadPoly_natDegree]
  norm_num

/-- 首一二次多项式的判别式是 `b ^ 2 - 4 c`。 -/
theorem quadPoly_discr (b c : K) :
    Polynomial.discr (quadPoly b c) = b ^ 2 - 4 * c := by
  rw [Polynomial.discr_of_degree_eq_two (quadPoly_degree b c)]
  simp [quadPoly]

/-- 判别式的二次特征：平方取 `1`，非平方取 `-1`。
这是 `λ(f) = (-1) ^ d χ(disc f)` 中的 `χ`。 -/
noncomputable def discrChar (a : K) : ℤ := by
  classical
  exact if IsSquare a then 1 else -1

/-- `quadPoly b c` 在 `x` 取零当且仅当 `x ^ 2 + b x + c = 0`。 -/
theorem quadPoly_isRoot_iff (b c x : K) :
    (quadPoly b c).IsRoot x ↔ x ^ 2 + b * x + c = 0 := by
  unfold quadPoly
  simp [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

/-- 有根当且仅当 `(2 x + b) ^ 2 = b ^ 2 - 4 c`。 -/
theorem quadPoly_root_iff_sq_discr (h2 : (2 : K) ≠ 0) (b c x : K) :
    (quadPoly b c).IsRoot x ↔ (2 * x + b) ^ 2 = b ^ 2 - 4 * c := by
  rw [quadPoly_isRoot_iff]
  constructor
  · intro h
    calc
      (2 * x + b) ^ 2 = 4 * (x ^ 2 + b * x + c) + (b ^ 2 - 4 * c) := by ring
      _ = b ^ 2 - 4 * c := by rw [h]; ring
  · intro h
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hzero : (4 : K) * (x ^ 2 + b * x + c) = 0 := by
      calc
        (4 : K) * (x ^ 2 + b * x + c) = (2 * x + b) ^ 2 - (b ^ 2 - 4 * c) := by ring
        _ = 0 := by rw [h]; ring
    exact (mul_eq_zero.mp hzero).resolve_left h4

/-- 有根当且仅当判别式是平方。 -/
theorem quadPoly_exists_root_iff_isSquare (h2 : (2 : K) ≠ 0) (b c : K) :
    (∃ x, (quadPoly b c).IsRoot x) ↔ IsSquare (b ^ 2 - 4 * c) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2 * x + b, ?_⟩
    simpa [pow_two] using ((quadPoly_root_iff_sq_discr h2 b c x).mp hx).symm
  · rintro ⟨y, hy⟩
    refine ⟨(y - b) * (2 : K)⁻¹, ?_⟩
    rw [quadPoly_root_iff_sq_discr h2]
    have hx : (2 : K) * ((y - b) * (2 : K)⁻¹) + b = y := by
      calc
        (2 : K) * ((y - b) * (2 : K)⁻¹) + b = (y - b) * ((2 : K) * (2 : K)⁻¹) + b := by
          ring
        _ = y := by rw [mul_inv_cancel₀ h2, mul_one]; ring
    rw [hx]
    simpa [pow_two] using hy.symm

/-- 首一二次多项式不可约当且仅当判别式非平方。 -/
theorem quadPoly_irreducible_iff_not_isSquare (h2 : (2 : K) ≠ 0) (b c : K) :
    Irreducible (quadPoly b c) ↔ ¬ IsSquare (b ^ 2 - 4 * c) := by
  have hdeg2 : 2 ≤ (quadPoly b c).natDegree := by
    rw [quadPoly_natDegree]
  have hdeg3 : (quadPoly b c).natDegree ≤ 3 := by
    rw [quadPoly_natDegree]
    norm_num
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three hdeg2 hdeg3,
    Polynomial.roots_eq_zero_iff_not_isRoot (quadPoly_monic b c).ne_zero, ← not_exists,
    quadPoly_exists_root_iff_isSquare h2 b c]

end FormalDerivativeParity
