import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.HahnSeries.Multiplication

import FormalDerivativeSchanuel.Positive.OmegaValues
import FormalDerivativeSchanuel.Positive.CarlitzFuncEq

/-!
# θ∞ 处的 Carlitz 理论（25 号 · 第 2 步·合，q = 2）

`k∞ = F₂((u))` 的示性数为 2（常数嵌入 `F₂ → k∞` 单射），于是：

* `carlitzD θ∞ n ≠ 0`，此前只在假设 `hD : ∀ m ≥ 1, θ^{2^m} ≠ θ` 下成立；
* Carlitz 指数函数方程 `exp_C(θz) = θ·exp_C(z) + exp_C(z)²` **无条件**成立。

两者都由 `thetaInf_pow_ne` 兑现，这是把 Carlitz 模与 Ω 放进同一个无穷位完备域的接合点。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- `k∞` 的示性数为 2。 -/
instance instCharP : CharP KInf 2 :=
  charP_of_injective_ringHom (f := (HahnSeries.C : ZMod 2 →+* KInf))
    HahnSeries.C_injective 2

/-- `carlitzD` 在 `θ = θ∞` 处非零，无需额外假设。 -/
theorem carlitzD_thetaInf_ne_zero (n : ℕ) :
    Carlitz.carlitzD thetaInf n ≠ 0 :=
  Carlitz.carlitzD_ne_zero thetaInf thetaInf_pow_ne n

/-- Carlitz 指数的一次项系数为 `1`（`θ = θ∞`）。 -/
theorem coeff_expCarlitz_thetaInf_one :
    PowerSeries.coeff 1 (Carlitz.expCarlitz thetaInf) = 1 :=
  Carlitz.coeff_expCarlitz_one thetaInf

/-- **Carlitz 指数函数方程在 `θ∞` 处无条件成立**。 -/
theorem expCarlitz_theta_thetaInf :
    Carlitz.expCarlitzTheta thetaInf =
      PowerSeries.C thetaInf * Carlitz.expCarlitz thetaInf +
        Carlitz.expCarlitz thetaInf * Carlitz.expCarlitz thetaInf :=
  Carlitz.expCarlitz_theta thetaInf thetaInf_pow_ne

end Omega
end Positive
end FormalDerivativeSchanuel
