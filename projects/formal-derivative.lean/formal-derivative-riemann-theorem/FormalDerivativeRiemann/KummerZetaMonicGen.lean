import FormalDerivativeRiemann.KummerAQVanishingGen
import FormalDerivativeRiemann.KummerGenLSeries

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意首一四次模的三次 L zeta 闭式（逻辑块 S7b）

S7a 的消失性（`A_n = 0, n ≥ d`，任意首一 `D`，`d ≡ 1 (mod 3)`）代入
S6f 的 `ZKserG_eq_ratio_gen`，得到**任意**（分裂或不可约）首一 `d` 次模的
仿射 zeta 闭式：

`exp(ΣN_r u^r/r) = ∏_{φ≠1}(Σ_{n<d}A_n u^n)·(1−u)⁻¹·(1−qu)⁻¹`。

特别地 `d = 4`：任意首一四次 `D`（不要求分裂）的三次 L 分子已完全显式。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **任意首一 `d ≡ 1 (mod 3)` 次模的 zeta 闭式**。 -/
theorem ZKserG_eq_ratio_monic_of_mod {D : k[X]} (hD : D.Monic) {d : ℕ}
    (hdeg : D.natDegree = d) (hd1 : 1 ≤ d) (hdmod : d % 3 = 1) :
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
  exact AQ_eq_zero_of_monic_of_mod hφ1 hφ3 hD hdeg hd1 hdmod hn

/-- **任意首一四次的 zeta 闭式**（`d = 4` 实例）。 -/
theorem ZKserG_eq_ratio_monic_quartic {D : k[X]} (hD : D.Monic)
    (hdeg : D.natDegree = 4) :
    ZKserG (k := k) (m := 3) D = ZratGenR (k := k) (m := 3) D 4 :=
  ZKserG_eq_ratio_monic_of_mod hD hdeg (by norm_num) (by norm_num)

end Kummer
end FormalDerivativeRiemann
