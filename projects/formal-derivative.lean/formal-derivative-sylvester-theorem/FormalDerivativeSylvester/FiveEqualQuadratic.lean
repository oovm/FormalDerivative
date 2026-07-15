import FormalDerivativeSylvester.FiveOrderObstructions

/-!
# 不同奇素位不能有相同的二次几何和

由 `σ(P²)=σ(Q²)` 得 `(P+Q)(P+Q+1)=0`。于是 `P=Q` 或 `Q=P+1`；
第二种情形使 `P,Q` 在 `0` 处的取值一零一，与奇支撑矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

private theorem f2_two_eq_zero : (2 : F2Poly) = 0 := CharTwo.two_eq_zero

/-- 二次几何和相等时，两个底数只差零或一。 -/
theorem eq_or_eq_add_one_of_geomSum_two_eq
    {P Q : F2Poly} (hEq : geomSum P 2 = geomSum Q 2) :
    P = Q ∨ Q = P + 1 := by
  rw [geomSum_two_eq, geomSum_two_eq] at hEq
  have hprod : (P + Q) * (P + Q + 1) = 0 := by
    have heq : P ^ 2 + P + 1 + (Q ^ 2 + Q + 1) = 0 := by
      rw [hEq]
      exact CharTwo.add_self_eq_zero _
    have hfinalEq :
        (P ^ 2 + P + 1) + (Q ^ 2 + Q + 1) = (P + Q) * (P + Q + 1) := by
      calc
        (P ^ 2 + P + 1) + (Q ^ 2 + Q + 1) =
            (P + Q) * (P + Q + 1) + 2 * (1 - P * Q) := by ring
        _ = (P + Q) * (P + Q + 1) := by rw [f2_two_eq_zero]; ring
    rw [← hfinalEq]
    exact heq
  rcases mul_eq_zero.mp hprod with hsum | hsum1
  · left
    calc
      P = P + (P + Q) := by rw [hsum, add_zero]
      _ = Q := by rw [← add_assoc, CharTwo.add_self_eq_zero P, zero_add]
  · right
    calc
      Q = P + (P + Q + 1) + 1 := by
        rw [show P + (P + Q + 1) + 1 = Q + (P + P) + (1 + 1) by ring,
          CharTwo.add_self_eq_zero P, CharTwo.add_self_eq_zero (1 : F2Poly)]
        simp
      _ = P + 1 := by rw [hsum1]; ring

/-- 两个在零点取值均为一的不同多项式没有相同的二次几何和。 -/
theorem no_eq_geomSum_two_of_distinct_eval_zero_one
    {P Q : F2Poly} (hP0 : eval 0 P = 1) (hQ0 : eval 0 Q = 1)
    (hPQ : P ≠ Q) (hEq : geomSum P 2 = geomSum Q 2) : False := by
  rcases eq_or_eq_add_one_of_geomSum_two_eq hEq with heq | heq1
  · exact hPQ heq
  · have heval := congrArg (eval (0 : ZMod 2)) heq1
    rw [eval_add, eval_one, hP0, hQ0] at heval
    have hone : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [hone] at heval
    exact zero_ne_one heval.symm

end

end FormalDerivativeSylvester
