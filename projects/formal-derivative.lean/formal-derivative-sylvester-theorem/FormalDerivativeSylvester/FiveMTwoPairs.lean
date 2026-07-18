import FormalDerivativeSylvester.FiveMinimalMTwo
import FormalDerivativeSylvester.FiveMTwoZeroPair

set_option maxHeartbeats 12800000

/-!
# `m=2` 中两个大点命中行的关闭

大点行迫使 `e=1`，且 `σ(T²)=PQRS`。若某个最小行命中 `T`，其次数方程为
`2a=k+2`。当 `a=1` 时只能有 `k=0`，于是 `σ(X²)=T`，与 `X∣σ(T²)`
的阶障碍矛盾。因此每个命中行都有 `a=2`、`k=2`。

两个命中行的原指数既为四，其在指数守恒中的三个内部来项就必须全部为一。
特别地，两个未命中 `T` 的行分别指向这两个命中行，且各自的另一个内部指数
为零。于是这两个零行的二次几何和都等于同一对命中素数的乘积，由
`no_eq_geomSum_two_of_distinct_eval_zero_one` 得到矛盾。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 命中 `T` 的行在 `m=2` 时必有原半指数二。 -/
theorem m_two_hit_half_exponent_eq_two
    {X Y Z W T : F2Poly} {a xy xz xw : ℕ}
    (hX : Irreducible X) (ha0 : 0 < a)
    (hxy1 : xy ≤ 1) (hxz1 : xz ≤ 1) (hxw1 : xw ≤ 1)
    (hdeg : 2 * a = xy + xz + xw + 2)
    (hEqX : geomSum X (2 * a) = Y ^ xy * Z ^ xz * W ^ xw * T)
    (hXdivT : X ∣ geomSum T 2) : a = 2 := by
  have ha12 : a = 1 ∨ a = 2 := by omega
  rcases ha12 with ha1 | ha2
  · have hxy0 : xy = 0 := by omega
    have hxz0 : xz = 0 := by omega
    have hxw0 : xw = 0 := by omega
    have hEqTwo : geomSum X 2 = T := by
      simpa [ha1, hxy0, hxz0, hxw0] using hEqX
    exact False.elim
      (not_dvd_geomSum_T_two_of_geomSum_P_two_eq_T hX hEqTwo hXdivT)
  · exact ha2

/-- 两个命中行确定后，两个零行给出相同二次几何和的矛盾。 -/
theorem no_m_two_hit_pair
    {X Y Z W : F2Poly}
    {ax ay az aw yx zx wx xy zy wy zw wz : ℕ}
    (hZW : Z ≠ W) (hZ0 : eval 0 Z = 1) (hW0 : eval 0 W = 1)
    (hax2 : ax = 2) (hay2 : ay = 2) (haz0 : 0 < az) (haw0 : 0 < aw)
    (hyx1 : yx ≤ 1) (hzx1 : zx ≤ 1) (hwx1 : wx ≤ 1)
    (hxy1 : xy ≤ 1) (hzy1 : zy ≤ 1) (hwy1 : wy ≤ 1)
    (hzw1 : zw ≤ 1) (hwz1 : wz ≤ 1)
    (hconsX : 2 * ax = yx + zx + wx + 1)
    (hconsY : 2 * ay = xy + zy + wy + 1)
    (hdegZ : 2 * az = zx + zy + zw)
    (hdegW : 2 * aw = wx + wy + wz)
    (hEqZ : geomSum Z (2 * az) = X ^ zx * Y ^ zy * W ^ zw)
    (hEqW : geomSum W (2 * aw) = X ^ wx * Y ^ wy * Z ^ wz) : False := by
  have hyx : yx = 1 := by omega
  have hzx : zx = 1 := by omega
  have hwx : wx = 1 := by omega
  have hxy : xy = 1 := by omega
  have hzy : zy = 1 := by omega
  have hwy : wy = 1 := by omega
  have haz1 : az = 1 := by omega
  have haw1 : aw = 1 := by omega
  have hzw : zw = 0 := by omega
  have hwz : wz = 0 := by omega
  have hEqZ2 : geomSum Z 2 = X * Y := by
    simpa [haz1, hzx, hzy, hzw] using hEqZ
  have hEqW2 : geomSum W 2 = X * Y := by
    simpa [haw1, hwx, hwy, hwz] using hEqW
  exact no_eq_geomSum_two_of_distinct_eval_zero_one hZ0 hW0 hZW
    (hEqZ2.trans hEqW2.symm)

end

end FormalDerivativeSylvester
