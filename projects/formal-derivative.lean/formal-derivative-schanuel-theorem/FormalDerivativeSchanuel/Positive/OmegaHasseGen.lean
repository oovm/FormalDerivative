import FormalDerivativeSchanuel.Positive.OmegaTwistGen
import FormalDerivativeSchanuel.Positive.OmegaHasse

/-!
# 一般 `q` 的跨特征 Hasse 三角系统（25 号 · 导子化验收）

把 `q = 2` 的 `OmegaHasse` 推广到任意有限域 `F`（`q = #F = p^f`）：

* 级数级 Frobenius 扭转：`Ω^{(-1)}(t) = (1 − t·u)·Ω(t)`，其中
  `Ω^{(-1)} = frobInvQ ∘ embedQ`，`Ω = embedQ(omegaSeriesG)`；
* Hasse 导数 `∂^(j)` 与线性因子乘积法则（来自通用的 `Omega.hassePS` 机器）
  给出**跨特征三角系统**
  `(∂^(j+1)Ω)^{(-1)} = (1−t·u)·∂^(j+1)Ω − u·∂^(j)Ω`（`j ≥ 0`）。

这是 `q = 2` 版 `omegaSeries_twist` 与 `hasse_twist` 的一般化；
Frobenius 扭转的系数层输入是上一块的 `frobInvQ_embedQ_omegaCoeffG`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- **级数级 Frobenius 扭转**：
`(frobInvQ ∘ embedQ)(Ω) = (1 − t·u)·embedQ(Ω)`。 -/
theorem omegaSeriesG_twist :
    PowerSeries.map (frobInvQ F) (PowerSeries.map (embedQ F) (omegaSeriesG F))
      = (1 - PowerSeries.C (embedQ F (uG F)) * PowerSeries.X)
        * PowerSeries.map (embedQ F) (omegaSeriesG F) := by
  apply PowerSeries.ext
  intro k
  rcases k with _ | k
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_omegaSeriesG F 0,
      omegaCoeffG_zero F, map_one, map_one]
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.X_mul, PowerSeries.coeff_zero_mul_X, mul_zero, sub_zero]
    rw [PowerSeries.coeff_map, coeff_omegaSeriesG F 0, omegaCoeffG_zero F, map_one]
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_omegaSeriesG F (k + 1)]
    rw [show PowerSeries.coeff (k + 1)
        ((1 - PowerSeries.C (embedQ F (uG F)) * PowerSeries.X)
          * PowerSeries.map (embedQ F) (omegaSeriesG F))
        = embedQ F (omegaCoeffG F (k + 1))
          - embedQ F (uG F) * embedQ F (omegaCoeffG F k) from by
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.X_mul, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_map,
        coeff_omegaSeriesG F (k + 1), PowerSeries.coeff_map, coeff_omegaSeriesG F k]]
    exact frobInvQ_embedQ_omegaCoeffG F k

/-- **跨特征 Hasse 三角系统**（一般 `q`）：
`(∂^(j+1)Ω)^{(-1)} = (1−t·u)·∂^(j+1)Ω − u·∂^(j)Ω`。 -/
theorem hasse_twist_G (j : ℕ) :
    PowerSeries.map (frobInvQ F)
        (Omega.hassePS (j + 1) (PowerSeries.map (embedQ F) (omegaSeriesG F)))
      = (1 - PowerSeries.C (embedQ F (uG F)) * PowerSeries.X)
          * Omega.hassePS (j + 1) (PowerSeries.map (embedQ F) (omegaSeriesG F))
        - PowerSeries.C (embedQ F (uG F))
          * Omega.hassePS j (PowerSeries.map (embedQ F) (omegaSeriesG F)) := by
  have h := congrArg (Omega.hassePS (j + 1)) (omegaSeriesG_twist F)
  rw [Omega.hassePS_one_sub_C_mul_X] at h
  rw [Omega.hassePS_map] at h
  exact h

end OmegaGen
end Positive
end FormalDerivativeSchanuel
