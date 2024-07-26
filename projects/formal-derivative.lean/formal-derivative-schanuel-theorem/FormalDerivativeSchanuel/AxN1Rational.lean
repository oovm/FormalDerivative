import Mathlib.FieldTheory.RatFunc.Basic

import FormalDerivativeSchanuel.AxN1Bridge
import FormalDerivativeSchanuel.RatFuncDerivation
import FormalDerivativeSchanuel.ConstantField

/-!
# `n = 1` Ax：`C(y) ≅ RatFunc C` 上的分式桥（B2-2）

在 `y` 对常数域 `C = ker D` 超越时，得到代入同态

```
φ : RatFunc C →ₐ[C] K,   X ↦ y,
```

并把多项式桥 [`polynomial_bridge`] 用商法则推成有理函数桥：

```
D (φ g) = φ (d/dX g) · D y,     g : RatFunc C,
```

其中 `d/dX` 是 B1 的 `ratFuncDerivation`。这是 minpoly 系数计数（B2-3）的直接前提。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel

namespace AxN1Rational

open Polynomial
open FormalDerivative
open AxN1
open RatFuncDeriv

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

/-- 代入同态 `RatFunc C →ₐ[C] K`，`X ↦ y`（需 `y` 对 `C` 超越）。 -/
noncomputable def phi (y : K) (hy : Transcendental (constantSubfield D hD) y) :
    RatFunc (constantSubfield D hD) →ₐ[constantSubfield D hD] K :=
  RatFunc.liftAlgHom (Polynomial.aeval y)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (Polynomial.aeval y)
      (by
        intro p q hpq
        have h : Polynomial.aeval y (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        exact sub_eq_zero.mp ((transcendental_iff.mp hy) (p - q) h)))

theorem phi_inj (y : K) (hy : Transcendental (constantSubfield D hD) y) :
    Function.Injective (phi D hD y hy) :=
  RatFunc.liftAlgHom_injective _ (by
    intro p q hpq
    have h : Polynomial.aeval y (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    exact sub_eq_zero.mp ((transcendental_iff.mp hy) (p - q) h))

/-- `φ` 在代表元 `mk a b` 上等于 `a(y)/b(y)`。 -/
theorem phi_mk (y : K) (hy : Transcendental (constantSubfield D hD) y)
    (a b : (constantSubfield D hD)[X]) :
    phi D hD y hy (RatFunc.mk a b) = Polynomial.aeval y a / Polynomial.aeval y b := by
  rw [RatFunc.mk_eq_div]
  exact RatFunc.liftAlgHom_apply_div _ _ a b

/-- `φ` 把 `X` 送到 `y`。 -/
theorem phi_X (y : K) (hy : Transcendental (constantSubfield D hD) y) :
    phi D hD y hy (RatFunc.X (K := constantSubfield D hD)) = y := by
  have hX : (RatFunc.X (K := constantSubfield D hD)) =
      RatFunc.mk (Polynomial.X : (constantSubfield D hD)[X]) 1 := by
    rw [RatFunc.mk_eq_div, ← RatFunc.algebraMap_X]
    simp
  rw [hX]
  show (phi D hD y hy) (RatFunc.mk (Polynomial.X : (constantSubfield D hD)[X]) 1) = y
  rw [phi_mk D hD y hy, Polynomial.aeval_X, Polynomial.aeval_one, div_one]

/-- 分式桥：`D (φ g) = φ (d/dX g) · D y`。 -/
theorem rational_bridge (y : K) (hy : Transcendental (constantSubfield D hD) y)
    (g : RatFunc (constantSubfield D hD)) :
    D (phi D hD y hy g) = phi D hD y hy (ratFuncDerivation g) * D y := by
  induction g using RatFunc.induction_on' with
  | _pq a b hb =>
    set A := Polynomial.aeval y a with hAdef
    set B := Polynomial.aeval y b with hBdef
    have hder : ratFuncDerivation (RatFunc.mk a b)
        = RatFunc.mk (ratFuncNq a b) (b ^ 2) := by
      change ratFuncDerivFun (RatFunc.mk a b) = _
      exact ratFuncDerivFun_mk a b hb
    rw [phi_mk D hD y hy a b, hder, phi_mk D hD y hy (ratFuncNq a b) (b ^ 2)]
    have hAn : D A = Polynomial.aeval y (Polynomial.derivative a) * D y :=
      polynomial_bridge D hD y a
    have hBn : D B = Polynomial.aeval y (Polynomial.derivative b) * D y :=
      polynomial_bridge D hD y b
    have hBne : B ≠ 0 := by
      rw [hBdef]
      intro h
      exact hb ((transcendental_iff.mp hy) b h)
    have hq : D (A / B) = B⁻¹ ^ 2 * (B * D A - A * D B) := by
      have h := Derivation.leibniz_div (derivInt D hD) A B
      rw [show (derivInt D hD) (A / B) = D (A / B) from rfl,
        show (derivInt D hD) A = D A from rfl,
        show (derivInt D hD) B = D B from rfl] at h
      simpa only [smul_eq_mul] using h
    rw [hq, hAn, hBn]
    have hNq : Polynomial.aeval y (ratFuncNq a b)
        = Polynomial.aeval y (Polynomial.derivative a) * B
          - A * Polynomial.aeval y (Polynomial.derivative b) := by
      simp only [ratFuncNq, map_sub, map_mul, hAdef, hBdef]
    have hb2 : Polynomial.aeval y (b ^ 2) = B ^ 2 := by
      simp only [map_pow, hBdef]
    rw [hNq, hb2]
    field_simp

end AxN1Rational

end FormalDerivativeSchanuel
