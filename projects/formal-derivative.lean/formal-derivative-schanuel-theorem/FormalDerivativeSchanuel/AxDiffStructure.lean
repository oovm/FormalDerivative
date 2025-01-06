import FormalDerivativeSchanuel.AxModelRow
import FormalDerivativeSchanuel.AxTraceNorm
import FormalDerivativeSchanuel.RatFuncDerivation
import Mathlib.RingTheory.Derivation.DifferentialRing

/-!
# 模型上的微分结构

把 `k(T)` 上的 `d/dT = ratFuncDerivation` 装箱成 mathlib 的 `Differential`，
以便调用 `AxTraceNorm` 的迹/范数公式与 `differentialFiniteDimensional` 的扩张。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxDiff

variable {k : Type*} [Field k]

/-- `d/dT` 作为 ℤ-导子的 `Differential` 结构。 -/
noncomputable instance instDifferentialRatFunc : Differential (RatFunc k) where
  deriv := by
    letI : Algebra ℤ (RatFunc k) := Ring.toIntAlgebra _
    exact
      { toFun := RatFuncDeriv.ratFuncDerivation (K := k)
        map_add' := fun x y => map_add (RatFuncDeriv.ratFuncDerivation (K := k)) x y
        map_smul' := fun n x => by
          have hn : RatFuncDeriv.ratFuncDerivation (K := k) (n : RatFunc k) = 0 := by
            rw [← map_intCast (algebraMap k (RatFunc k)) n]
            exact Derivation.map_algebraMap _ _
          rw [zsmul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hn, mul_zero,
            add_zero, zsmul_eq_mul]
          simp
        map_one_eq_zero' := by
          simp
        leibniz' := fun x y =>
          Derivation.leibniz (RatFuncDeriv.ratFuncDerivation (K := k)) x y }

/-- 装箱后的导子逐点等于 `d/dT`。 -/
@[simp]
theorem instDifferentialRatFunc_apply (z : RatFunc k) :
    (Differential.deriv (R := RatFunc k)) z = RatFuncDeriv.ratFuncDerivation z :=
  rfl

end AxDiff

end FormalDerivativeSchanuel
