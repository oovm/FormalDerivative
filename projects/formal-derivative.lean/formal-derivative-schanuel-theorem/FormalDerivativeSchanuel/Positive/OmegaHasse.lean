import FormalDerivativeSchanuel.Positive.OmegaHalf

/-!
# 跨特征 Hasse 三角系统（25 号 · 导子化验收，q = 2）

在幂级数上定义 Hasse 导数 `∂^(j) f = Σ_k C(k+j,j)·c_{k+j}·t^k`。本块交付：

* `∂^(j)` 与系数环同态交换：`∂^(j)(map φ f) = map φ (∂^(j) f)`；
* 线性因子的 Hasse 乘积法则
  `∂^(j+1)((1−cX)·f) = (1−cX)·∂^(j+1)f − c·∂^(j)f`；
* 代入 `Ω` 的 Frobenius 扭转方程 `Ω^{(-1)}=(1−tu)Ω`，得**跨特征三角系统**
  `(∂^(j+1)Ω)^{(-1)} = (1−tu)·∂^(j+1)Ω − u·∂^(j)Ω`（`j ≥ 0`）。

这正是 25 号要求的「Hasse 高阶导数系统实际产生点值结论」的形式层：
导数来自形式导数框架，Frobenius 扭转保乘法但不满足 Leibniz 法则，
两者由该三角系统耦合。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

/-- 幂级数的 Hasse 导数 `∂^(j)`。 -/
noncomputable def hassePS {R : Type*} [CommSemiring R] (j : ℕ) (f : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun k => (Nat.choose (k + j) j : R) * PowerSeries.coeff (k + j) f

@[simp]
theorem coeff_hassePS {R : Type*} [CommSemiring R] (j k : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff k (hassePS j f)
      = (Nat.choose (k + j) j : R) * PowerSeries.coeff (k + j) f :=
  PowerSeries.coeff_mk k _

/-- Hasse 导数与系数环同态交换。 -/
theorem hassePS_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (j : ℕ) (f : PowerSeries R) :
    hassePS j (PowerSeries.map φ f) = PowerSeries.map φ (hassePS j f) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_hassePS, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_hassePS, map_mul,
    map_natCast]

/-! ## 线性因子的 Hasse 乘积法则 -/

theorem coeff_one_sub_C_mul_X_mul_zero {R : Type*} [CommRing R] (c : R)
    (f : PowerSeries R) :
    PowerSeries.coeff 0 ((1 - PowerSeries.C c * PowerSeries.X) * f)
      = PowerSeries.coeff 0 f := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.X_mul, PowerSeries.coeff_zero_mul_X, mul_zero, sub_zero]

theorem coeff_one_sub_C_mul_X_mul_succ {R : Type*} [CommRing R] (c : R)
    (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.C c * PowerSeries.X) * f)
      = PowerSeries.coeff (n + 1) f - c * PowerSeries.coeff n f := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.X_mul, PowerSeries.coeff_succ_mul_X]

/-- **线性因子的 Hasse 乘积法则**：
`∂^(j+1)((1−cX)·f) = (1−cX)·∂^(j+1)f − c·∂^(j)f`。 -/
theorem hassePS_one_sub_C_mul_X {R : Type*} [CommRing R] (c : R) (j : ℕ)
    (f : PowerSeries R) :
    hassePS (j + 1) ((1 - PowerSeries.C c * PowerSeries.X) * f)
      = (1 - PowerSeries.C c * PowerSeries.X) * hassePS (j + 1) f
        - PowerSeries.C c * hassePS j f := by
  apply PowerSeries.ext
  intro k
  rcases k with _ | k
  · rw [coeff_hassePS]
    rw [show (0 + (j + 1)) = j + 1 by omega, Nat.choose_self, Nat.cast_one, one_mul,
      coeff_one_sub_C_mul_X_mul_succ c f j]
    rw [map_sub, coeff_one_sub_C_mul_X_mul_zero, PowerSeries.coeff_C_mul,
      coeff_hassePS, coeff_hassePS]
    rw [show (0 + (j + 1)) = j + 1 by omega, Nat.choose_self, Nat.cast_one, one_mul,
      show (0 + j) = j by omega, Nat.choose_self, Nat.cast_one, one_mul]
  · rw [coeff_hassePS]
    rw [show (k + 1 + (j + 1)) = (k + j + 1) + 1 by omega,
      coeff_one_sub_C_mul_X_mul_succ c f (k + j + 1)]
    rw [map_sub, coeff_one_sub_C_mul_X_mul_succ c (hassePS (j + 1) f) k,
      PowerSeries.coeff_C_mul, coeff_hassePS, coeff_hassePS, coeff_hassePS]
    rw [show (k + 1 + (j + 1)) = (k + j + 1) + 1 by omega,
      show (k + (j + 1)) = k + j + 1 by omega,
      show (k + 1 + j) = k + j + 1 by omega]
    have hpas : (Nat.choose ((k + j + 1) + 1) (j + 1) : R)
        = (Nat.choose (k + j + 1) j : R) + (Nat.choose (k + j + 1) (j + 1) : R) := by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    rw [hpas]
    ring

/-! ## 代入 Ω 的三角系统 -/

/-- **跨特征 Hasse 三角系统**（未归一化形式）：
`(∂^(j+1)Ω)^{(-1)} = (1−t·u)·∂^(j+1)Ω − u·∂^(j)Ω`。 -/
theorem hasse_twist (j : ℕ) :
    PowerSeries.map frobInv
        (hassePS (j + 1) (PowerSeries.map embedHalf omegaSeries))
      = (1 - PowerSeries.C (embedHalf uInf) * PowerSeries.X)
          * hassePS (j + 1) (PowerSeries.map embedHalf omegaSeries)
        - PowerSeries.C (embedHalf uInf)
          * hassePS j (PowerSeries.map embedHalf omegaSeries) := by
  have h := congrArg (hassePS (j + 1)) omegaSeries_twist
  rw [hassePS_one_sub_C_mul_X] at h
  rw [hassePS_map] at h
  exact h

end Omega
end Positive
end FormalDerivativeSchanuel
