import FormalDerivativeSylvester.DerivativeDegreeBoundsRest
import FormalDerivativeSylvester.CaseThreeExponents

/-!
# Case 3 中 S 行的两种导数差距

记 `A=a4+b4`、`δ=deg P=deg Q`。无奇偶前提的公共因子界给出
`(c4-1)deg R+(A-2)δ<deg S`；当 `c4` 为偶数时，`c4` 对应的导数项不消失，
可加强为 `c4 deg R+(A-2)δ<deg S`。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 任意 `c4` 的公共因子次数下界。 -/
theorem case3_general_derivative_gap
    {P Q R S : F2Poly} {a4 b4 c4 : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hR : Irreducible R)
    (hPQdeg : P.natDegree = Q.natDegree)
    (hEqS : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4) :
    (c4 - 1) * R.natDegree + ((a4 + b4) - 2) * P.natDegree < S.natDegree := by
  have hgen := natDegree_lt_of_geomSum_two_eq_three_pow_general
    hS hSM hP hQ hR hEqS
  rw [← hPQdeg] at hgen
  have hAB : (a4 + b4) - 2 ≤ (a4 - 1) + (b4 - 1) := by omega
  have hle := Nat.mul_le_mul_right P.natDegree hAB
  have hle' : (a4 + b4 - 2) * P.natDegree ≤
      (a4 - 1) * P.natDegree + (b4 - 1) * P.natDegree := by
    rw [← Nat.add_mul]
    exact hle
  omega

/-- `c4` 为偶数时的加强次数下界。 -/
theorem case3_even_c4_derivative_gap
    {P Q R S : F2Poly} {a4 b4 c4 : ℕ}
    (hS : Irreducible S) (hSM : S.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hR : Irreducible R)
    (hPQdeg : P.natDegree = Q.natDegree) (hc4 : Even c4)
    (hEqS : geomSum S 2 = P ^ a4 * Q ^ b4 * R ^ c4) :
    c4 * R.natDegree + ((a4 + b4) - 2) * P.natDegree < S.natDegree := by
  have hgen := natDegree_lt_of_geomSum_two_eq_three_pow_parity
    hS hSM hP hQ hR hEqS
  rw [← hPQdeg] at hgen
  have hc4exp : parityFactorExp c4 = c4 := by simp [parityFactorExp, hc4]
  rw [hc4exp] at hgen
  have hAB : (a4 + b4) - 2 ≤ parityFactorExp a4 + parityFactorExp b4 := by
    unfold parityFactorExp
    split_ifs <;> omega
  have hle := Nat.mul_le_mul_right P.natDegree hAB
  have hle' : (a4 + b4 - 2) * P.natDegree ≤
      parityFactorExp a4 * P.natDegree + parityFactorExp b4 * P.natDegree := by
    rw [← Nat.add_mul]
    exact hle
  omega

end

end FormalDerivativeSylvester
