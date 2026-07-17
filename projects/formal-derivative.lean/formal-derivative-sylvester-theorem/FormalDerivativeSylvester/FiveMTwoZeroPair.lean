import FormalDerivativeSylvester.FiveEqualQuadratic

/-!
# `m=2` 中两个未命中 `T` 的最小行

设 `X,Y` 是未命中 `T` 的两个一次行，`Z,W` 是命中 `T` 的两个二次行。
`Z,W` 的指数守恒迫使来自其他三个最小行的指数都为一。于是 `X,Y`
各只有指向 `Z,W` 的两条边，故两个二次几何和都等于 `Z*W`，矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 指定 `X,Y` 为零命中对时的矛盾。 -/
theorem no_m_two_zero_pair
    {X Y Z W : F2Poly} {u v xz xw yz yw wz zw : ℕ}
    (hXY : X ≠ Y)
    (hX0 : eval 0 X = 1) (hY0 : eval 0 Y = 1)
    (hxz1 : xz ≤ 1) (hyz1 : yz ≤ 1) (hwz1 : wz ≤ 1)
    (hxw1 : xw ≤ 1) (hyw1 : yw ≤ 1) (hzw1 : zw ≤ 1)
    (hKX : 2 = v + xz + xw)
    (hKY : 2 = u + yz + yw)
    (hconsZ : 4 = xz + yz + wz + 1)
    (hconsW : 4 = xw + yw + zw + 1)
    (hEqX : geomSum X 2 = Y ^ v * Z ^ xz * W ^ xw)
    (hEqY : geomSum Y 2 = X ^ u * Z ^ yz * W ^ yw) : False := by
  have hxz : xz = 1 := by omega
  have hyz : yz = 1 := by omega
  have hwz : wz = 1 := by omega
  have hxw : xw = 1 := by omega
  have hyw : yw = 1 := by omega
  have hzw : zw = 1 := by omega
  have hv : v = 0 := by omega
  have hu : u = 0 := by omega
  have hEqX' : geomSum X 2 = Z * W := by
    rw [hEqX, hv, hxz, hxw]
    simp
  have hEqY' : geomSum Y 2 = Z * W := by
    rw [hEqY, hu, hyz, hyw]
    simp
  exact no_eq_geomSum_two_of_distinct_eval_zero_one hX0 hY0 hXY
    (hEqX'.trans hEqY'.symm)

end

end FormalDerivativeSylvester
