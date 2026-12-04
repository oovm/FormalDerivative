import FormalDerivativeSylvester.GeneralEuler

/-!
# 局部几何和与三素幂的次数等式

`deg S(P,a) = a deg P`。因此一旦局部和分解为其他三个素幂，
比较两边次数就得到四因子消元所用的线性方程。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 不可约首一多项式的次数为正。 -/
theorem natDegree_pos_of_monic_irreducible {P : F2Poly}
    (hP : Irreducible P) (hPM : P.Monic) : 0 < P.natDegree := by
  by_contra h
  have h0 : P.natDegree = 0 := by omega
  exact hP.not_isUnit (hPM.natDegree_eq_zero.mp h0 ▸ isUnit_one)

/-- 局部等比和的次数恰为 `a deg P`。 -/
theorem natDegree_geomSum {P : F2Poly} (hP : Irreducible P) (hPM : P.Monic)
    (a : ℕ) : (geomSum P a).natDegree = a * P.natDegree := by
  have hPpos := natDegree_pos_of_monic_irreducible hP hPM
  induction a with
  | zero => simp [geomSum]
  | succ a ih =>
      rw [geomSum_succ]
      have hlt : (geomSum P a).natDegree < (P ^ (a + 1)).natDegree := by
        rw [ih, natDegree_pow]
        nlinarith
      rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_pow]

/-- 三个素幂乘积的次数等于各次数的加权和。 -/
theorem natDegree_three_pow {Q R S : F2Poly}
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0) (u v w : ℕ) :
    (Q ^ u * R ^ v * S ^ w).natDegree =
      u * Q.natDegree + v * R.natDegree + w * S.natDegree := by
  have hQu : Q ^ u ≠ 0 := pow_ne_zero u hQ
  have hRv : R ^ v ≠ 0 := pow_ne_zero v hR
  have hSw : S ^ w ≠ 0 := pow_ne_zero w hS
  have hRS : R ^ v * S ^ w ≠ 0 := mul_ne_zero hRv hSw
  rw [show Q ^ u * R ^ v * S ^ w = Q ^ u * (R ^ v * S ^ w) by ring,
    natDegree_mul hQu hRS, natDegree_mul hRv hSw,
    natDegree_pow, natDegree_pow, natDegree_pow]
  omega

/-- 局部和等于三素幂时的次数方程。 -/
theorem geomSum_eq_three_pow_natDegree
    {P Q R S : F2Poly} {a u v w : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hR : Irreducible R) (hS : Irreducible S)
    (hEq : geomSum P a = Q ^ u * R ^ v * S ^ w) :
    a * P.natDegree =
      u * Q.natDegree + v * R.natDegree + w * S.natDegree := by
  rw [← natDegree_geomSum hP hPM a, hEq,
    natDegree_three_pow hQ.ne_zero hR.ne_zero hS.ne_zero u v w]

/-- 局部和等于单个素幂时的次数方程。 -/
theorem geomSum_eq_pow_natDegree
    {P Q : F2Poly} {a b : ℕ}
    (hP : Irreducible P) (hPM : P.Monic) (hQ : Irreducible Q)
    (hEq : geomSum P a = Q ^ b) :
    a * P.natDegree = b * Q.natDegree := by
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  rw [← natDegree_geomSum hP hPM a, hEq, natDegree_pow]

end

end FormalDerivativeSylvester
