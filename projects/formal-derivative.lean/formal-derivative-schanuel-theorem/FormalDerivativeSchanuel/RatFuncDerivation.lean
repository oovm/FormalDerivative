import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Derivation.Basic

/-!
# `C(y)` 上的标准导子 `d/dy`

Ax 定理 `n = 1` 的迹–留数证明需要一个不可再约的底座：有理函数域
`K(X)`（即 `RatFunc K`，对应某个域上的 `C(y)`）上的标准导子
`d/dX`，它满足 `X′ = 1`、杀死系数域 `K`。

mathlib 目前**没有**"把多项式导子延拓到分式域"的引理，`RatFunc` 也没有导数。
本文件亲手构造该导子：

* `ratFuncNq p q = p′ * q - p * q′`：商法则的分子；
* `ratFuncDerivFun (p / q) = (p′q - pq′) / q²`，用 `RatFunc.liftOn'`
  定义，良定义性由 `p/q = ap/aq` 时分子分母同乘 `a²` 抵消得到；
* 证明它是 `K`-线性、满足 Leibniz 律，从而得到 `Derivation K (RatFunc K) (RatFunc K)`；
* 证明 `ratFuncDerivation X = 1`，以及它对多项式像就是形式导数
  `ratFuncDerivation (algebraMap p) = algebraMap (p′)`。

这是 `n = 1` 代数独立性的"B1 门禁"砖：后续的归一化桥梁与一元有理障碍都以它为落点。
本文件不涉及任何超出 Lean 标准公理的内容。
-/

set_option maxHeartbeats 1600000

namespace FormalDerivativeSchanuel

namespace RatFuncDeriv

open Polynomial

variable {K : Type*} [Field K]

/-- 商法则的分子：`p′ * q - p * q′`。 -/
noncomputable def ratFuncNq (p q : K[X]) : K[X] :=
  derivative p * q - p * derivative q

theorem ratFuncMk_add (p q p' q' : K[X]) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    RatFunc.mk p q + RatFunc.mk p' q' = RatFunc.mk (p * q' + p' * q) (q * q') := by
  rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, RatFunc.mk_eq_div, map_mul]
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hq0 : algebraMap K[X] (RatFunc K) q ≠ 0 := fun h => hq (hinj (by rw [map_zero]; exact h))
  have hq'0 : algebraMap K[X] (RatFunc K) q' ≠ 0 := fun h => hq' (hinj (by rw [map_zero]; exact h))
  field_simp
  simp only [map_add, map_mul]
  ring

theorem ratFuncMk_mul (p q p' q' : K[X]) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    RatFunc.mk p q * RatFunc.mk p' q' = RatFunc.mk (p * p') (q * q') := by
  rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, RatFunc.mk_eq_div, map_mul]
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hq0 : algebraMap K[X] (RatFunc K) q ≠ 0 := fun h => hq (hinj (by rw [map_zero]; exact h))
  have hq'0 : algebraMap K[X] (RatFunc K) q' ≠ 0 := fun h => hq' (hinj (by rw [map_zero]; exact h))
  field_simp
  simp only [map_mul]
  ring

/-- 有理函数上的候选导数：`p/q ↦ (p′q - pq′) / q²`。 -/
noncomputable def ratFuncDerivFun (x : RatFunc K) : RatFunc K :=
  x.liftOn' (fun p q => RatFunc.mk (ratFuncNq p q) (q ^ 2))
    (by
      intro p q a hq ha
      unfold ratFuncNq
      rw [RatFunc.mk_eq_mk]
      · simp only [derivative_mul]
        ring
      · exact pow_ne_zero 2 (mul_ne_zero ha hq)
      · exact pow_ne_zero 2 hq)

/-- 在代表元 `p/q` 上取值。 -/
theorem ratFuncDerivFun_mk (p q : K[X]) (_hq : q ≠ 0) :
    ratFuncDerivFun (RatFunc.mk p q) = RatFunc.mk (ratFuncNq p q) (q ^ 2) := by
  unfold ratFuncDerivFun
  rw [RatFunc.liftOn'_mk (f := fun p q => RatFunc.mk (ratFuncNq p q) (q ^ 2))]
  intro p
  simp [ratFuncNq]

theorem ratFuncDerivFun_add (x y : RatFunc K) :
    ratFuncDerivFun (x + y) = ratFuncDerivFun x + ratFuncDerivFun y := by
  induction x using RatFunc.induction_on' with
  | _pq p q hq =>
    induction y using RatFunc.induction_on' with
    | _pq p' q' hq' =>
      have hqq' : q * q' ≠ 0 := mul_ne_zero hq hq'
      have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
      have hq'2 : q' ^ 2 ≠ 0 := pow_ne_zero 2 hq'
      have key : RatFunc.mk p q + RatFunc.mk p' q' =
          RatFunc.mk (p * q' + p' * q) (q * q') := ratFuncMk_add p q p' q' hq hq'
      have key2 : RatFunc.mk (ratFuncNq p q) (q ^ 2) +
            RatFunc.mk (ratFuncNq p' q') (q' ^ 2) =
          RatFunc.mk (ratFuncNq p q * q' ^ 2 + ratFuncNq p' q' * q ^ 2) (q ^ 2 * q' ^ 2) :=
        ratFuncMk_add (ratFuncNq p q) (q ^ 2) (ratFuncNq p' q') (q' ^ 2) hq2 hq'2
      rw [key, ratFuncDerivFun_mk _ _ hqq', ratFuncDerivFun_mk _ _ hq,
        ratFuncDerivFun_mk _ _ hq', key2]
      unfold ratFuncNq
      rw [RatFunc.mk_eq_mk]
      · simp only [derivative_mul, derivative_add]
        ring
      · exact pow_ne_zero 2 hqq'
      · exact mul_ne_zero hq2 hq'2

theorem ratFuncDerivFun_smul (c : K) (x : RatFunc K) :
    ratFuncDerivFun (c • x) = c • ratFuncDerivFun x := by
  induction x using RatFunc.induction_on' with
  | _pq p q hq =>
    rw [show c • RatFunc.mk p q = RatFunc.mk (c • p) q from (RatFunc.mk_smul c p q).symm]
    rw [ratFuncDerivFun_mk (c • p) q hq, ratFuncDerivFun_mk p q hq]
    rw [show c • RatFunc.mk (ratFuncNq p q) (q ^ 2) =
        RatFunc.mk (c • ratFuncNq p q) (q ^ 2) from
      (RatFunc.mk_smul c (ratFuncNq p q) (q ^ 2)).symm]
    rw [show ratFuncNq (c • p) q = c • ratFuncNq p q by
      unfold ratFuncNq
      rw [derivative_smul]
      simp only [smul_sub, Polynomial.smul_eq_C_mul]
      ring]

theorem ratFuncDerivFun_mul (x y : RatFunc K) :
    ratFuncDerivFun (x * y) = x * ratFuncDerivFun y + y * ratFuncDerivFun x := by
  induction x using RatFunc.induction_on' with
  | _pq p q hq =>
    induction y using RatFunc.induction_on' with
    | _pq p' q' hq' =>
      have hqq' : q * q' ≠ 0 := mul_ne_zero hq hq'
      have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
      have hq'2 : q' ^ 2 ≠ 0 := pow_ne_zero 2 hq'
      have key : RatFunc.mk p q * RatFunc.mk p' q' =
          RatFunc.mk (p * p') (q * q') := ratFuncMk_mul p q p' q' hq hq'
      have hy : RatFunc.mk p q * RatFunc.mk (ratFuncNq p' q') (q' ^ 2) =
          RatFunc.mk (p * ratFuncNq p' q') (q * q' ^ 2) := ratFuncMk_mul p q _ _ hq hq'2
      have hx : RatFunc.mk p' q' * RatFunc.mk (ratFuncNq p q) (q ^ 2) =
          RatFunc.mk (p' * ratFuncNq p q) (q' * q ^ 2) := ratFuncMk_mul p' q' _ _ hq' hq2
      have hsum : RatFunc.mk (p * ratFuncNq p' q') (q * q' ^ 2) +
            RatFunc.mk (p' * ratFuncNq p q) (q' * q ^ 2) =
          RatFunc.mk
            (p * ratFuncNq p' q' * (q' * q ^ 2) + p' * ratFuncNq p q * (q * q' ^ 2))
            ((q * q' ^ 2) * (q' * q ^ 2)) :=
        ratFuncMk_add _ _ _ _ (mul_ne_zero hq hq'2) (mul_ne_zero hq' hq2)
      rw [key, ratFuncDerivFun_mk _ _ hqq', ratFuncDerivFun_mk _ _ hq,
        ratFuncDerivFun_mk _ _ hq', hy, hx, hsum]
      unfold ratFuncNq
      rw [RatFunc.mk_eq_mk]
      · simp only [derivative_mul]
        ring
      · exact pow_ne_zero 2 hqq'
      · exact mul_ne_zero (mul_ne_zero hq hq'2) (mul_ne_zero hq' hq2)

/-- `C(y) = K(X)` 上的标准导子 `d/dX`。 -/
noncomputable def ratFuncDerivation : Derivation K (RatFunc K) (RatFunc K) where
  toFun := ratFuncDerivFun
  map_add' := ratFuncDerivFun_add
  map_smul' := ratFuncDerivFun_smul
  map_one_eq_zero' := by
    have h1 : (1 : RatFunc K) = RatFunc.mk 1 1 := by rw [RatFunc.mk_one, map_one]
    change ratFuncDerivFun (1 : RatFunc K) = 0
    rw [h1, ratFuncDerivFun_mk 1 1 one_ne_zero]
    unfold ratFuncNq
    simp [RatFunc.mk_eq_div]
  leibniz' := fun a b => by
    change ratFuncDerivFun (a * b) = a • ratFuncDerivFun b + b • ratFuncDerivFun a
    rw [ratFuncDerivFun_mul]
    simp only [smul_eq_mul]

/-- 该导子把变量送到 `1`。 -/
theorem ratFuncDerivation_X : ratFuncDerivation (RatFunc.X (K := K)) = 1 := by
  change ratFuncDerivFun (RatFunc.X (K := K)) = 1
  have hX : RatFunc.X (K := K) = RatFunc.mk (Polynomial.X : K[X]) (1 : K[X]) :=
    (RatFunc.mk_one (Polynomial.X)).symm
  rw [hX, ratFuncDerivFun_mk (Polynomial.X) (1 : K[X]) one_ne_zero]
  unfold ratFuncNq
  simp [RatFunc.mk_eq_div]

/-- 该导子杀死系数域 `K`。 -/
theorem ratFuncDerivation_C (c : K) : ratFuncDerivation (RatFunc.C c) = 0 := by
  have hC : RatFunc.C c = RatFunc.mk (Polynomial.C c) 1 := by
    rw [RatFunc.mk_one]
    exact (RingHom.congr_fun RatFunc.algebraMap_comp_C c).symm
  change ratFuncDerivFun (RatFunc.C c) = 0
  rw [hC, ratFuncDerivFun_mk (Polynomial.C c) 1 one_ne_zero]
  unfold ratFuncNq
  simp [RatFunc.mk_eq_div]

/-- 该导子在多项式像上就是形式导数：`d/dX (p(X)) = p′(X)`。 -/
theorem ratFuncDerivation_algebraMap (p : K[X]) :
    ratFuncDerivation (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (derivative p) := by
  have hp : algebraMap K[X] (RatFunc K) p = RatFunc.mk p 1 := (RatFunc.mk_one p).symm
  change ratFuncDerivFun (algebraMap K[X] (RatFunc K) p) = _
  rw [hp, ratFuncDerivFun_mk p 1 one_ne_zero]
  unfold ratFuncNq
  rw [show derivative p * 1 - p * derivative (1 : K[X]) = derivative p by simp]
  simp only [one_pow]
  exact RatFunc.mk_one (derivative p)

end RatFuncDeriv

end FormalDerivativeSchanuel
