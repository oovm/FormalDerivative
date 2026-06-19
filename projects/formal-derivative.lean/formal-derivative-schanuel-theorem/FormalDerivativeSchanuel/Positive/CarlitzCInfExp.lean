import FormalDerivativeSchanuel.Positive.ValuationExtension
import FormalDerivativeSchanuel.Positive.CarlitzEvalGen

/-!
# Carlitz 指数到 `C∞` 的基域桥接

把 `k∞ = LaurentSeries F` 上已经证明对所有 `z` 收敛的 Carlitz 指数，
通过连续的 `cInfBaseMap` 映入所选代数闭包完备化。

本文件只处理定义域仍在 `k∞` 中的指数值；任意 `z : C∞` 的收敛与解析延拓
需要另外利用完备化值群的增长估计，不能由本文件的基域映射自动推出。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]

/-- 映入 `C∞` 的第 `n` 个 Carlitz 指数项。 -/
noncomputable def carlitzCInfExpTerm (z : LaurentSeries F) (n : ℕ) : carlitzCInf F :=
  cInfBaseMap (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))
    ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
      * z ^ (Fintype.card F ^ n))

/-- 基域中的所有 `z` 映射到 `C∞` 后，指数项仍可和。 -/
theorem summable_carlitzCInfExpTerm (z : LaurentSeries F) :
    Summable (carlitzCInfExpTerm F z) := by
  let v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)) := Valued.v
  exact (summable_expCarlitzEvalG F z).map (cInfBaseMap v)
    (continuous_cInfBaseMap_valued (K := LaurentSeries F)
      (Γ := WithZero (Multiplicative ℤ)))

/-- `C∞` 中仅在基域像上定义的 Carlitz 指数级数。 -/
noncomputable def carlitzCInfExpBase (z : LaurentSeries F) : carlitzCInf F :=
  ∑' n, carlitzCInfExpTerm F z n

/-- **基域指数与完备化映射交换**。 -/
theorem cInfBaseMap_expCarlitzEvalG (z : LaurentSeries F) :
    cInfBaseMap (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))
        (expCarlitzEvalG F z)
      = carlitzCInfExpBase F z := by
  let v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)) := Valued.v
  have hsum := summable_expCarlitzEvalG F z
  have hcont := continuous_cInfBaseMap_valued (K := LaurentSeries F)
    (Γ := WithZero (Multiplicative ℤ))
  rw [expCarlitzEvalG, Summable.map_tsum hsum (cInfBaseMap v) hcont]
  rfl

end OmegaGen
end Positive
end FormalDerivativeSchanuel
