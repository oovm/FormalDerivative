import FormalDerivativeSylvester.FiveEqualQuadratic

/-!
# 同度二次几何和的公共素因子

若 `H` 同时整除 `σ(X²)` 与 `σ(Y²)`，则它整除两者之和，即
`(X+Y)(X+Y+1)`。当 `X,Y,H` 同度首一时，两个因子的次数都严格小于
`deg H`，故只能为零。`X+Y+1=0` 又与奇支撑在零点的取值冲突。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

private theorem f2_two_eq_zero : (2 : F2Poly) = 0 := CharTwo.two_eq_zero

/-- 同度首一多项式 `X,Y` 的二次几何和不能被同一个同度不可约素数同时整除。 -/
theorem no_common_sameDegree_dvd_geomSum_two
    {X Y H : F2Poly}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hH : Irreducible H) (hHM : H.Monic)
    (hXH : X.natDegree = H.natDegree) (hYH : Y.natDegree = H.natDegree)
    (hX0 : eval 0 X = 1) (hY0 : eval 0 Y = 1) (hXY : X ≠ Y)
    (hHX : H ∣ geomSum X 2) (hHY : H ∣ geomSum Y 2) : False := by
  have hHsum : H ∣ geomSum X 2 + geomSum Y 2 := dvd_add hHX hHY
  have hEq : geomSum X 2 + geomSum Y 2 = (X + Y) * (X + Y + 1) := by
    rw [geomSum_two_eq, geomSum_two_eq]
    calc
      X ^ 2 + X + 1 + (Y ^ 2 + Y + 1) =
          (X + Y) * (X + Y + 1) + 2 * (1 - X * Y) := by ring
      _ = (X + Y) * (X + Y + 1) := by rw [f2_two_eq_zero]; ring
  rw [hEq] at hHsum
  have hHpos : 0 < H.natDegree := natDegree_pos_of_monic_irreducible hH hHM
  have hXYlt : (X + Y).natDegree < H.natDegree := by
    rw [← hXH]
    exact natDegree_add_lt_of_monic_sameDegree hXM hYM (hXH.trans hYH.symm) (by omega)
  have hXY1lt : (X + Y + 1).natDegree < H.natDegree := by
    rw [natDegree_add_one]
    exact hXYlt
  rcases (prime_of_irreducible hH).dvd_or_dvd hHsum with hdiv | hdiv
  · have hzero : X + Y = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hdiv hne
      omega
    have hXYeq : X = Y := by
      calc
        X = X + (X + Y) := by rw [hzero, add_zero]
        _ = Y := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    exact hXY hXYeq
  · have hzero : X + Y + 1 = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hdiv hne
      omega
    have heval := congrArg (eval (0 : ZMod 2)) hzero
    simp only [eval_add, eval_one, hX0, hY0] at heval
    have hone : (1 : ZMod 2) + 1 + 1 = 1 := by decide
    rw [hone, eval_zero] at heval
    exact zero_ne_one heval.symm

end

end FormalDerivativeSylvester
