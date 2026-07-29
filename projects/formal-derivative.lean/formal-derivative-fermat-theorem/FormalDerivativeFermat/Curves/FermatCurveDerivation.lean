import FormalDerivativeFermat.Experiments.FermatCurveFunctionField
import FormalDerivativeFermat.Experiments.FractionDerivation

/-!
# 费马曲线函数域上的切向导子

把坐标环上的切向导子经商映射下降，再用分式域延拓定理提升到
`K(C_3)`。最终得到函数域上的导子 `D`，满足

`D(u) = v^2`，`D(v) = -u^2`，

且 Wronskian `u D(v) - v D(u) = -1`。

这完成了 F4 中“导子显式延拓到分式域”的最后一项。
-/

namespace FormalDerivative

open MvPolynomial

variable (K : Type*) [Field K] [DecidableEq K] [CharZero K]

/-- 坐标环。 -/
abbrev CurveCoordinateRing : Type _ :=
  MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3}

/-- 坐标环上的切向导子，直接用商映射的 `Derivation.liftOfSurjective` 构造。 -/
noncomputable def curveQuotientDerivation' :
    Derivation K (CurveCoordinateRing K) (CurveCoordinateRing K) :=
  Derivation.liftOfSurjective
    (f := Ideal.Quotient.mkₐ K (Ideal.span {curveRelation K 3}))
    (hf := Ideal.Quotient.mkₐ_surjective (R₁ := K) (I := Ideal.span {curveRelation K 3}))
    (d := curveDerivation K 3) (by
      intro x hx
      change Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) x = 0 at hx
      change Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (curveDerivation K 3 x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      exact curveRelation_stable K 3 x hx)

/-- 商导子在代表元上的取值（`mkₐ` 形式）。 -/
theorem curveQuotientDerivation'_mkₐ (a : MvPolynomial (Fin 2) K) :
    curveQuotientDerivation' K
        (Ideal.Quotient.mkₐ K (Ideal.span {curveRelation K 3}) a) =
      Ideal.Quotient.mkₐ K (Ideal.span {curveRelation K 3}) (curveDerivation K 3 a) := by
  rw [curveQuotientDerivation']
  exact Derivation.liftOfSurjective_apply _ _ a

/-- 商导子在代表元上的取值。 -/
theorem curveQuotientDerivation'_mk (a : MvPolynomial (Fin 2) K) :
    curveQuotientDerivation' K (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) a) =
      Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (curveDerivation K 3 a) := by
  simpa [Ideal.Quotient.mkₐ_eq_mk] using curveQuotientDerivation'_mkₐ K a

/-- 费马曲线函数域上的切向导子。 -/
noncomputable def curveFunctionFieldDerivation :
    Derivation K (CurveFunctionField K) (CurveFunctionField K) :=
  fractionDerivation (R := K) (A := CurveCoordinateRing K)
    (F := CurveFunctionField K) (curveQuotientDerivation' K)

/-- 函数域导子在 `u` 上的取值。 -/
theorem curveFunctionFieldDerivation_u :
    curveFunctionFieldDerivation K (curveU K) = (curveV K) ^ 2 := by
  have hD : curveQuotientDerivation' K
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0)) =
      Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
        (MvPolynomial.X 1 ^ (3 - 1)) := by
    rw [curveQuotientDerivation'_mk, curveDerivation_X0]
  calc
    curveFunctionFieldDerivation K (curveU K)
        = algebraMap (CurveCoordinateRing K) (CurveFunctionField K)
            (curveQuotientDerivation' K
              (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0))) := by
      simpa [curveFunctionFieldDerivation, curveU] using
        fractionDerivation_algebraMap (R := K) (A := CurveCoordinateRing K)
          (F := CurveFunctionField K) (curveQuotientDerivation' K)
          (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 0))
    _ = algebraMap (CurveCoordinateRing K) (CurveFunctionField K)
          (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
            (MvPolynomial.X 1 ^ (3 - 1))) := by rw [hD]
    _ = (curveV K) ^ (3 - 1) := by
      rw [map_pow (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})) (MvPolynomial.X 1)]
      simp [curveV]
    _ = (curveV K) ^ 2 := by norm_num

/-- 函数域导子在 `v` 上的取值。 -/
theorem curveFunctionFieldDerivation_v :
    curveFunctionFieldDerivation K (curveV K) = -((curveU K) ^ 2) := by
  have hD : curveQuotientDerivation' K
      (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1)) =
      Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
        (-(MvPolynomial.X 0 ^ (3 - 1))) := by
    rw [curveQuotientDerivation'_mk, curveDerivation_X1]
  calc
    curveFunctionFieldDerivation K (curveV K)
        = algebraMap (CurveCoordinateRing K) (CurveFunctionField K)
            (curveQuotientDerivation' K
              (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1))) := by
      simpa [curveFunctionFieldDerivation, curveV] using
        fractionDerivation_algebraMap (R := K) (A := CurveCoordinateRing K)
          (F := CurveFunctionField K) (curveQuotientDerivation' K)
          (Ideal.Quotient.mk (Ideal.span {curveRelation K 3}) (MvPolynomial.X 1))
    _ = algebraMap (CurveCoordinateRing K) (CurveFunctionField K)
          (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})
            (-(MvPolynomial.X 0 ^ (3 - 1)))) := by rw [hD]
    _ = -((curveU K) ^ (3 - 1)) := by
      rw [map_neg, map_pow (Ideal.Quotient.mk (Ideal.span {curveRelation K 3})) (MvPolynomial.X 0)]
      simp [curveU]
    _ = -((curveU K) ^ 2) := by norm_num

/-- 函数域上的 Wronskian 恒等式：`u D(v) - v D(u) = -1`。 -/
theorem curveFunctionFieldDerivation_wronskian :
    curveU K * curveFunctionFieldDerivation K (curveV K) -
      curveV K * curveFunctionFieldDerivation K (curveU K) = -1 := by
  rw [curveFunctionFieldDerivation_u, curveFunctionFieldDerivation_v]
  have h := curveU_pow_add_curveV_pow K
  linear_combination -h

end FormalDerivative
