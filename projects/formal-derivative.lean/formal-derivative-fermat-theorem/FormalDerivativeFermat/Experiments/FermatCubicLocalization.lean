import FormalDerivativeFermat.Experiments.FermatCubicDivisor
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# 费马三次曲线的点理想与求值

对曲线上的点 `(a, b)`（`a^3 + b^3 = 1`），求值 `K[u,v]/(u^3+v^3-1) → K` 下降为
环同态 `curveEvalQuotient`，其核 `curvePointIdeal` 是极大理想。这是把「曲线上的点」
变成可计算的极大理想的第一步，供后续局部化定义 `ord`。
-/

namespace FormalDerivative

open MvPolynomial

variable (K : Type*) [Field K] [DecidableEq K] [CharZero K]

/-- 费马三次曲线的坐标环 `K[u,v]/(u^3+v^3-1)`。 -/
abbrev CurveRing : Type _ :=
  MvPolynomial (Fin 2) K ⧸ Ideal.span {curveRelation K 3}

/-- 求值 `(u,v) ↦ (a,b)` 下降到坐标环。 -/
noncomputable def curveEvalQuotient (a b : K) (h : a ^ 3 + b ^ 3 = 1) :
    CurveRing K →+* K :=
  Ideal.Quotient.lift _ (curveEvalAt K a b)
    (fun x hx => curveEvalAt_eq_zero_of_mem_span K (curveEvalAt_relation_three K a b h) hx)

@[simp] theorem curveEvalQuotient_mk (a b : K) (h : a ^ 3 + b ^ 3 = 1)
    (x : MvPolynomial (Fin 2) K) :
    curveEvalQuotient K a b h (Ideal.Quotient.mk _ x) = curveEvalAt K a b x := by
  simp [curveEvalQuotient]

@[simp] theorem curveEvalQuotient_X0 (a b : K) (h : a ^ 3 + b ^ 3 = 1) :
    curveEvalQuotient K a b h (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = a := by
  rw [curveEvalQuotient_mk, curveEvalAt_X0]

@[simp] theorem curveEvalQuotient_X1 (a b : K) (h : a ^ 3 + b ^ 3 = 1) :
    curveEvalQuotient K a b h (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = b := by
  rw [curveEvalQuotient_mk, curveEvalAt_X1]

theorem curveEvalQuotient_surjective (a b : K) (h : a ^ 3 + b ^ 3 = 1) :
    Function.Surjective (curveEvalQuotient K a b h) := by
  intro c
  exact ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), by
    rw [curveEvalQuotient_mk, curveEvalAt_C]⟩

/-- 点 `(a,b)` 对应的极大理想（求值的核）。 -/
noncomputable def curvePointIdeal (a b : K) (h : a ^ 3 + b ^ 3 = 1) : Ideal (CurveRing K) :=
  RingHom.ker (curveEvalQuotient K a b h)

theorem curvePointIdeal_isMaximal (a b : K) (h : a ^ 3 + b ^ 3 = 1) :
    (curvePointIdeal K a b h).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (curveEvalQuotient_surjective K a b h)

theorem mem_curvePointIdeal_iff (a b : K) (h : a ^ 3 + b ^ 3 = 1) (x : CurveRing K) :
    x ∈ curvePointIdeal K a b h ↔ curveEvalQuotient K a b h x = 0 :=
  RingHom.mem_ker

theorem curvePointIdeal_isPrime (a b : K) (h : a ^ 3 + b ^ 3 = 1) :
    (curvePointIdeal K a b h).IsPrime :=
  (curvePointIdeal_isMaximal K a b h).isPrime

/-- 点处局部环的单位判定：坐标环元素在局部化中可逆，当且仅当它在点处求值非零。 -/
theorem isUnit_algebraMap_iff (a b : K) (h : a ^ 3 + b ^ 3 = 1)
    [hP : (curvePointIdeal K a b h).IsPrime] (x : CurveRing K) :
    IsUnit (algebraMap (CurveRing K)
      (Localization (curvePointIdeal K a b h).primeCompl) x) ↔
      curveEvalQuotient K a b h x ≠ 0 := by
  rw [IsLocalization.AtPrime.isUnit_to_map_iff
      (Localization (curvePointIdeal K a b h).primeCompl) (curvePointIdeal K a b h) x,
    Ideal.mem_primeCompl_iff, mem_curvePointIdeal_iff]

end FormalDerivative
