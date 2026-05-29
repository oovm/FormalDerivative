import FormalDerivativeRiemann.KummerZetaMonicGen
import FormalDerivativeRiemann.KummerCubicBaseChangeGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意首一 `d ≡ 2 (mod 3)` 次模的 zeta 闭式（逻辑块 S39）

与 S7b 的 `ZKserG_eq_ratio_monic_of_mod`（`d ≡ 1`）配对：用 S16 的
`AQ_eq_zero_of_monic_of_mod_sq`（`A_n = 0, n ≥ d`）代入 S6f 的
`ZKserG_eq_ratio_gen`，得到任意首一 `d ≡ 2 (mod 3)` 次模的仿射 zeta 闭式

`exp(ΣN_r u^r/r) = ∏_{φ≠1}(Σ_{n<d}A_n u^n)·(1−u)⁻¹·(1−qu)⁻¹`。

两分支合并覆盖全部 `3 ∤ d`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **任意首一 `d ≡ 2 (mod 3)` 次模的 zeta 闭式**。 -/
theorem ZKserG_eq_ratio_monic_of_mod_sq {D : k[X]} (hD : D.Monic) {d : ℕ}
    (hdeg : D.natDegree = d) (hd1 : 1 ≤ d) (hdmod : d % 3 = 2) :
    ZKserG (k := k) (m := 3) D = ZratGenR (k := k) (m := 3) D d := by
  have hDpos : 0 < D.natDegree := by
    rw [hdeg]
    exact hd1
  refine ZKserG_eq_ratio_gen (k := k) (m := 3) D hDpos hd1 ?_
  intro φ hφ n hn
  rw [sK, Finset.mem_erase] at hφ
  obtain ⟨hne, -⟩ := hφ
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  exact AQ_eq_zero_of_monic_of_mod_sq hφ1 hφ3 hD hdeg hd1 hdmod hn

end Kummer
end FormalDerivativeRiemann
