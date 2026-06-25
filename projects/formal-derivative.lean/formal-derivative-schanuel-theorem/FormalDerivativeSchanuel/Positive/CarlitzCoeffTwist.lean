import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import FormalDerivativeSchanuel.Positive.RatFuncDegreeEigen

/-!
# Carlitz–Pellarin 系数域上的 Frobenius 扭转

这里严格区分两个变量：

* `θ` 是内层 `RatFunc F` 的变量，代表系数域 `F(θ)` 的生成元；
* `t` 是外层 `RatFunc (RatFunc F)` 的变量，代表插值所用的独立变量。

`ratFuncThetaPow` 把 `θ` 送到 `θ^q`，并保持 `F` 的系数不变。随后
`ratFuncCoeffFrob` 把这个系数映射作用到外层有理函数的系数上，同时固定 `t`。

注意 `θ ↦ θ^q` 在 `F(θ)` 上不是满射，因此这里首先得到的是域嵌入，而不是
`F(θ)` 的自同构。文件后半在 `U = AlgebraicClosure F(θ)` 上另行构造逆
Frobenius 自同构 `σ`，满足 `σ(x^(p^f)) = x`。这里 `t` 是外层有理函数变量，
不属于该系数闭包；不声称在同时含独立 `t` 的域上存在固定 `t` 的这种全域根映射。
-/

namespace FormalDerivativeSchanuel
namespace Positive
namespace CarlitzCoeffTwist

noncomputable section

open Polynomial

open scoped nonZeroDivisors Polynomial

variable (F : Type*) [Field F]

/-- 内层多项式环 `Polynomial F` 上的映射：`∑ aᵢ θⁱ ↦ ∑ aᵢ θ^(q*i)`。 -/
def polynomialThetaPow (q : ℕ) [NeZero q] : Polynomial F →+* Polynomial F :=
  (Polynomial.expand F q).toRingHom

@[simp]
theorem polynomialThetaPow_apply (q : ℕ) [NeZero q] (P : Polynomial F) :
    polynomialThetaPow F q P = Polynomial.expand F q P :=
  rfl

@[simp]
theorem polynomialThetaPow_C (q : ℕ) [NeZero q] (a : F) :
    polynomialThetaPow F q (C a) = C a := by
  simp [polynomialThetaPow]

@[simp]
theorem polynomialThetaPow_X (q : ℕ) [NeZero q] :
    polynomialThetaPow F q X = X ^ q := by
  simp [polynomialThetaPow]

theorem polynomialThetaPow_injective (q : ℕ) [NeZero q] :
    Function.Injective (polynomialThetaPow F q) :=
  Polynomial.expand_injective (NeZero.pos q)

/-- `polynomialThetaPow` 把非零多项式仍送到非零多项式。 -/
theorem polynomialThetaPow_nonZeroDivisors_le_comap (q : ℕ) [NeZero q] :
    (Polynomial F)⁰ ≤ (Polynomial F)⁰.comap (polynomialThetaPow F q) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (polynomialThetaPow_injective F q)

/-- `F(θ)` 上的系数 Frobenius 嵌入，`θ ↦ θ^q`。 -/
def ratFuncThetaPow (q : ℕ) [NeZero q] : RatFunc F →+* RatFunc F :=
  RatFunc.mapRingHom (polynomialThetaPow F q)
    (polynomialThetaPow_nonZeroDivisors_le_comap F q)

theorem ratFuncThetaPow_injective (q : ℕ) [NeZero q] :
    Function.Injective (ratFuncThetaPow F q) := by
  rw [ratFuncThetaPow, RatFunc.coe_mapRingHom_eq_coe_map]
  exact RatFunc.map_injective _ (polynomialThetaPow_nonZeroDivisors_le_comap F q)
    (polynomialThetaPow_injective F q)

/-- 多项式嵌入与 `θ ↦ θ^q` 交换。 -/
@[simp]
theorem ratFuncThetaPow_algebraMap_polynomial (q : ℕ) [NeZero q] (P : Polynomial F) :
    ratFuncThetaPow F q (algebraMap (Polynomial F) (RatFunc F) P) =
      algebraMap (Polynomial F) (RatFunc F) (polynomialThetaPow F q P) := by
  rw [ratFuncThetaPow, RatFunc.coe_mapRingHom_eq_coe_map]
  simpa using RatFunc.map_apply_div
    (polynomialThetaPow F q)
    (polynomialThetaPow_nonZeroDivisors_le_comap F q) P 1

/-- `F(θ)` 中的常数 `a : F` 被固定。 -/
@[simp]
theorem ratFuncThetaPow_C (q : ℕ) [NeZero q] (a : F) :
    ratFuncThetaPow F q (algebraMap F (RatFunc F) a) =
      algebraMap F (RatFunc F) a := by
  have hC : algebraMap F (RatFunc F) a =
      algebraMap (Polynomial F) (RatFunc F) (C a) :=
    (RatFunc.algebraMap_C a).symm
  calc
    ratFuncThetaPow F q (algebraMap F (RatFunc F) a) =
        ratFuncThetaPow F q (algebraMap (Polynomial F) (RatFunc F) (C a)) :=
      congrArg _ hC
    _ = algebraMap (Polynomial F) (RatFunc F)
        (polynomialThetaPow F q (C a)) :=
      ratFuncThetaPow_algebraMap_polynomial F q (C a)
    _ = algebraMap (Polynomial F) (RatFunc F) (C a) := by
      rw [polynomialThetaPow_C]
    _ = algebraMap F (RatFunc F) a := RatFunc.algebraMap_C a

/-- 系数域生成元 `θ`。 -/
def theta : RatFunc F := RatFunc.X

/-- `θ ↦ θ^q`。 -/
@[simp]
theorem ratFuncThetaPow_theta (q : ℕ) [NeZero q] :
    ratFuncThetaPow F q (theta F) = theta F ^ q := by
  rw [theta, ← RatFunc.algebraMap_X, ratFuncThetaPow_algebraMap_polynomial,
    polynomialThetaPow_X, map_pow, RatFunc.algebraMap_X]

/-- 外层多项式环 `F(θ)[t]` 上的系数映射；外层变量 `t` 不动。 -/
def polynomialCoeffFrob (q : ℕ) [NeZero q] :
    Polynomial (RatFunc F) →+* Polynomial (RatFunc F) :=
  Polynomial.mapRingHom (ratFuncThetaPow F q)

theorem polynomialCoeffFrob_injective (q : ℕ) [NeZero q] :
    Function.Injective (polynomialCoeffFrob F q) :=
  Polynomial.map_injective _ (ratFuncThetaPow_injective F q)

theorem polynomialCoeffFrob_nonZeroDivisors_le_comap (q : ℕ) [NeZero q] :
    (Polynomial (RatFunc F))⁰ ≤
      (Polynomial (RatFunc F))⁰.comap (polynomialCoeffFrob F q) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (polynomialCoeffFrob_injective F q)

/-- `F(θ)(t)` 上的 coefficient Frobenius：作用于 `θ` 的有理函数，固定 `t`。 -/
def ratFuncCoeffFrob (q : ℕ) [NeZero q] :
    RatFunc (RatFunc F) →+* RatFunc (RatFunc F) :=
  RatFunc.mapRingHom (polynomialCoeffFrob F q)
    (polynomialCoeffFrob_nonZeroDivisors_le_comap F q)

theorem ratFuncCoeffFrob_injective (q : ℕ) [NeZero q] :
    Function.Injective (ratFuncCoeffFrob F q) := by
  rw [ratFuncCoeffFrob, RatFunc.coe_mapRingHom_eq_coe_map]
  exact RatFunc.map_injective _ (polynomialCoeffFrob_nonZeroDivisors_le_comap F q)
    (polynomialCoeffFrob_injective F q)

/-- 外层多项式嵌入与 coefficient Frobenius 交换。 -/
@[simp]
theorem ratFuncCoeffFrob_algebraMap_polynomial (q : ℕ) [NeZero q]
    (P : Polynomial (RatFunc F)) :
    ratFuncCoeffFrob F q (algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) P) =
      algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) (polynomialCoeffFrob F q P) := by
  rw [ratFuncCoeffFrob, RatFunc.coe_mapRingHom_eq_coe_map]
  simpa using RatFunc.map_apply_div
    (polynomialCoeffFrob F q)
    (polynomialCoeffFrob_nonZeroDivisors_le_comap F q) P 1

/-- 外层有理函数中的系数 `x : F(θ)` 按 `ratFuncThetaPow` 变化。 -/
@[simp]
theorem ratFuncCoeffFrob_C (q : ℕ) [NeZero q] (x : RatFunc F) :
    ratFuncCoeffFrob F q (algebraMap (RatFunc F) (RatFunc (RatFunc F)) x) =
      algebraMap (RatFunc F) (RatFunc (RatFunc F)) (ratFuncThetaPow F q x) := by
  have hC : algebraMap (RatFunc F) (RatFunc (RatFunc F)) x =
      algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) (C x) :=
    (RatFunc.algebraMap_C x).symm
  calc
    ratFuncCoeffFrob F q (algebraMap (RatFunc F) (RatFunc (RatFunc F)) x) =
        ratFuncCoeffFrob F q
          (algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) (C x)) :=
      congrArg _ hC
    _ = algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F))
        (polynomialCoeffFrob F q (C x)) :=
      ratFuncCoeffFrob_algebraMap_polynomial F q (C x)
    _ = algebraMap (RatFunc F) (RatFunc (RatFunc F)) (ratFuncThetaPow F q x) := by
      simp [polynomialCoeffFrob, RatFunc.algebraMap_C]

/-- `F` 中的常数被双层映射固定。 -/
@[simp]
theorem ratFuncCoeffFrob_const (q : ℕ) [NeZero q] (a : F) :
    ratFuncCoeffFrob F q
        (algebraMap F (RatFunc (RatFunc F)) a) =
      algebraMap F (RatFunc (RatFunc F)) a := by
  change ratFuncCoeffFrob F q
      (algebraMap (RatFunc F) (RatFunc (RatFunc F)) (algebraMap F (RatFunc F) a)) =
    algebraMap F (RatFunc (RatFunc F)) a
  rw [ratFuncCoeffFrob_C, ratFuncThetaPow_C]
  exact (IsScalarTower.algebraMap_apply F (RatFunc F) (RatFunc (RatFunc F)) a).symm

/-- 插值变量 `t`。 -/
def t : RatFunc (RatFunc F) := RatFunc.X

/-- `t` 被固定。 -/
@[simp]
theorem ratFuncCoeffFrob_t (q : ℕ) [NeZero q] :
    ratFuncCoeffFrob F q (t F) = t F := by
  rw [t, ← RatFunc.algebraMap_X, ratFuncCoeffFrob_algebraMap_polynomial]
  simp [polynomialCoeffFrob, RatFunc.algebraMap_X]

/-- 作为外层常数的 `θ` 被送到 `θ^q`。 -/
@[simp]
theorem ratFuncCoeffFrob_theta (q : ℕ) [NeZero q] :
    ratFuncCoeffFrob F q
        (algebraMap (RatFunc F) (RatFunc (RatFunc F)) (theta F)) =
      algebraMap (RatFunc F) (RatFunc (RatFunc F)) (theta F ^ q) := by
  rw [ratFuncCoeffFrob_C, ratFuncThetaPow_theta]

/-- 当 `q = #F` 时的专用形式；`#F ≠ 0` 由域的非空性自动提供。 -/
theorem ratFuncCoeffFrob_theta_card [Fintype F] :
    ratFuncCoeffFrob F (Fintype.card F)
        (algebraMap (RatFunc F) (RatFunc (RatFunc F)) (theta F)) =
      algebraMap (RatFunc F) (RatFunc (RatFunc F)) (theta F ^ Fintype.card F) :=
  ratFuncCoeffFrob_theta F (Fintype.card F)

/-! ## 系数代数闭包上的 q 次根自同构

令 `K = F(θ)`、`U = AlgebraicClosure K`。这里的 `t` 不属于 `U`；它是外层
插值变量。因此下面的 `σ` 只作用于系数，不会错误地固定 `U` 中的超越元 `t`。
-/

/-- 系数域 `F(θ)`。 -/
abbrev ThetaField := RatFunc F

/-- 系数域 `F(θ)` 的代数闭包。 -/
abbrev CoeffAlgebraicClosure := AlgebraicClosure (RatFunc F)

variable (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- `U` 上的 `q = p^f` 次 Frobenius 自同构；正向把 `x` 送到 `x^q`。 -/
def coeffFrobeniusEquiv (f : ℕ) :
    CoeffAlgebraicClosure F ≃+* CoeffAlgebraicClosure F :=
  iterateFrobeniusEquiv (CoeffAlgebraicClosure F) p f

@[simp]
theorem coeffFrobeniusEquiv_apply (f : ℕ) (x : CoeffAlgebraicClosure F) :
    coeffFrobeniusEquiv F p f x = x ^ p ^ f :=
  iterateFrobeniusEquiv_def (CoeffAlgebraicClosure F) p f x

/-- 取 `q` 次根的自同构 `σ`，即 `coeffFrobeniusEquiv` 的逆。 -/
def coeffRootEquiv (f : ℕ) :
    CoeffAlgebraicClosure F ≃+* CoeffAlgebraicClosure F :=
  (coeffFrobeniusEquiv F p f).symm

/-- 核心恒等式：`σ(x^q) = x`，其中 `q = p^f`。 -/
@[simp]
theorem coeffRootEquiv_pow (f : ℕ) (x : CoeffAlgebraicClosure F) :
    coeffRootEquiv F p f (x ^ p ^ f) = x := by
  exact (coeffFrobeniusEquiv F p f).symm_apply_apply x

/-- 等价地，`σ(x)^q = x`。 -/
@[simp]
theorem coeffRootEquiv_pow_apply (f : ℕ) (x : CoeffAlgebraicClosure F) :
    coeffRootEquiv F p f x ^ p ^ f = x := by
  exact (coeffFrobeniusEquiv F p f).apply_symm_apply x

/-- `σ` 固定 `F` 的常数。 -/
@[simp]
theorem coeffRootEquiv_const (f : ℕ) [Fintype F]
    (hcard : Fintype.card F = p ^ f) (a : F) :
    coeffRootEquiv F p f (algebraMap F (CoeffAlgebraicClosure F) a) =
      algebraMap F (CoeffAlgebraicClosure F) a := by
  have hq : (algebraMap F (CoeffAlgebraicClosure F) a) ^ p ^ f =
      algebraMap F (CoeffAlgebraicClosure F) a := by
    rw [← map_pow, ← hcard, FiniteField.pow_card]
  have h := coeffRootEquiv_pow F p f
    (algebraMap F (CoeffAlgebraicClosure F) a)
  rw [hq] at h
  exact h

/-- `σ` 的不动点恰为满足 `d^q=d` 的系数。 -/
theorem coeffRootEquiv_fixed_iff_pow_card (f : ℕ) (d : CoeffAlgebraicClosure F) :
    coeffRootEquiv F p f d = d ↔ d ^ p ^ f = d := by
  constructor
  · intro hd
    have h := coeffRootEquiv_pow_apply F p f d
    rwa [hd] at h
  · intro hd
    have h := coeffRootEquiv_pow F p f d
    rw [hd] at h
    exact h

/-- `σ(θ^q) = θ`。这里 `θ` 是嵌入 `U` 的系数域生成元。 -/
theorem coeffRootEquiv_theta_pow (f : ℕ) :
    coeffRootEquiv F p f
        (algebraMap (ThetaField F) (CoeffAlgebraicClosure F) (theta F) ^ p ^ f) =
      algebraMap (ThetaField F) (CoeffAlgebraicClosure F) (theta F) :=
  coeffRootEquiv_pow F p f _

/-! ## 系数 Frobenius 保持 `t`-次数 -/

open FormalDerivativeSchanuel.Kubota RatFunc

/-- 多项式系数映射保持次数，因为它是系数域上的单射环同态。 -/
theorem polynomialCoeffFrob_natDegree (q : ℕ) [NeZero q]
    (P : Polynomial (RatFunc F)) :
    (polynomialCoeffFrob F q P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (ratFuncThetaPow_injective F q) P

/-- 有理函数系数映射保持 `t` 的整数次数。 -/
theorem ratFuncCoeffFrob_intDegree (q : ℕ) [NeZero q] (x : RatFunc (RatFunc F)) :
    intDegree (ratFuncCoeffFrob F q x) = intDegree x := by
  by_cases hx : x = 0
  · rw [hx, map_zero, intDegree_zero]
  · have hnum : x.num ≠ 0 := RatFunc.num_ne_zero hx
    have hden : x.denom ≠ 0 := x.denom_ne_zero
    have hmapnum : polynomialCoeffFrob F q x.num ≠ 0 :=
      Polynomial.map_ne_zero hnum
    have hmapden : polynomialCoeffFrob F q x.denom ≠ 0 :=
      Polynomial.map_ne_zero hden
    rw [← x.num_div_denom, ratFuncCoeffFrob, RatFunc.coe_mapRingHom_eq_coe_map,
      RatFunc.map_apply_div_ne_zero _ _ _ _ hden]
    have hmapnum' : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F))
        (polynomialCoeffFrob F q x.num) ≠ 0 := by
      exact RatFunc.algebraMap_ne_zero hmapnum
    have hmapden' : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F))
        (polynomialCoeffFrob F q x.denom) ≠ 0 := by
      exact RatFunc.algebraMap_ne_zero hmapden
    rw [intDegree_div hmapnum' hmapden']
    rw [intDegree_polynomial, intDegree_polynomial, polynomialCoeffFrob_natDegree,
      polynomialCoeffFrob_natDegree]
    have hnum' : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) x.num ≠ 0 :=
      RatFunc.algebraMap_ne_zero hnum
    have hden' : algebraMap (Polynomial (RatFunc F)) (RatFunc (RatFunc F)) x.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero hden
    rw [intDegree_div hnum' hden', intDegree_polynomial, intDegree_polynomial]

/-! ## 取根自同构提升到 `U(t)` -/

/-- 系数自同构在多项式环上的映射。 -/
def polynomialCoeffMap (f : ℕ) :
    Polynomial (CoeffAlgebraicClosure F) →+* Polynomial (CoeffAlgebraicClosure F) :=
  Polynomial.mapRingHom (coeffRootEquiv F p f).toRingHom

/-- 系数自同构在多项式环上的等价。 -/
def polynomialCoeffEquiv (f : ℕ) :
    Polynomial (CoeffAlgebraicClosure F) ≃+* Polynomial (CoeffAlgebraicClosure F) :=
  RingEquiv.ofBijective (polynomialCoeffMap F p f) ⟨
    Polynomial.map_injective _ (coeffRootEquiv F p f).injective, by
      intro P
      refine ⟨P.map (coeffRootEquiv F p f).symm.toRingHom, ?_⟩
      rw [polynomialCoeffMap]
      change (P.map (coeffRootEquiv F p f).symm.toRingHom).map
        (coeffRootEquiv F p f).toRingHom = P
      rw [Polynomial.map_map]
      simp⟩

/-- `U(t)` 上的系数取根自同构，固定独立变量 `t`。 -/
def ratFuncRootEquiv (f : ℕ) :
    RatFunc (CoeffAlgebraicClosure F) ≃+* RatFunc (CoeffAlgebraicClosure F) :=
  IsFractionRing.ringEquivOfRingEquiv (polynomialCoeffEquiv F p f)

@[simp]
theorem ratFuncRootEquiv_algebraMap_polynomial (f : ℕ)
    (P : Polynomial (CoeffAlgebraicClosure F)) :
    ratFuncRootEquiv F p f (algebraMap _ _ P) =
      algebraMap _ _ (polynomialCoeffEquiv F p f P) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ P

/-- 取根自同构保持 `t` 的整数次数。 -/
theorem ratFuncRootEquiv_intDegree (f : ℕ)
    (x : RatFunc (CoeffAlgebraicClosure F)) :
    intDegree (ratFuncRootEquiv F p f x) = intDegree x := by
  by_cases hx : x = 0
  · rw [hx, map_zero, intDegree_zero]
  · have hnum : x.num ≠ 0 := RatFunc.num_ne_zero hx
    have hden : x.denom ≠ 0 := x.denom_ne_zero
    have hnum' : algebraMap (Polynomial (CoeffAlgebraicClosure F))
        (RatFunc (CoeffAlgebraicClosure F)) x.num ≠ 0 := RatFunc.algebraMap_ne_zero hnum
    have hden' : algebraMap (Polynomial (CoeffAlgebraicClosure F))
        (RatFunc (CoeffAlgebraicClosure F)) x.denom ≠ 0 := RatFunc.algebraMap_ne_zero hden
    rw [← x.num_div_denom, map_div₀, ratFuncRootEquiv_algebraMap_polynomial,
      ratFuncRootEquiv_algebraMap_polynomial]
    have hmapnum : polynomialCoeffEquiv F p f x.num ≠ 0 :=
      (polynomialCoeffEquiv F p f).map_ne_zero_iff.mpr hnum
    have hmapden : polynomialCoeffEquiv F p f x.denom ≠ 0 :=
      (polynomialCoeffEquiv F p f).map_ne_zero_iff.mpr hden
    have hmapnum' : algebraMap (Polynomial (CoeffAlgebraicClosure F))
        (RatFunc (CoeffAlgebraicClosure F)) (polynomialCoeffEquiv F p f x.num) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hmapnum
    have hmapden' : algebraMap (Polynomial (CoeffAlgebraicClosure F))
        (RatFunc (CoeffAlgebraicClosure F)) (polynomialCoeffEquiv F p f x.denom) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hmapden
    rw [intDegree_div hmapnum' hmapden', intDegree_polynomial, intDegree_polynomial]
    have hdeg : ∀ P, (polynomialCoeffEquiv F p f P).natDegree = P.natDegree := by
      intro P
      exact Polynomial.natDegree_map_eq_of_injective (coeffRootEquiv F p f).injective P
    rw [hdeg, hdeg, intDegree_div hnum' hden', intDegree_polynomial, intDegree_polynomial]

end

end CarlitzCoeffTwist
end Positive
end FormalDerivativeSchanuel
