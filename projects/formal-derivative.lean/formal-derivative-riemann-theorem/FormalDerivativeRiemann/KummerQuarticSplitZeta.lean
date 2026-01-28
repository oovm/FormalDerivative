import FormalDerivativeRiemann.KummerQuarticSplitLead
import FormalDerivativeRiemann.KummerCubicLSeries
import FormalDerivativeRiemann.KummerSplitVanishing

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 分裂四次的 Euler 系数消失与三次 L zeta 闭式（逻辑块 S6d）

`D = ∏_{i∈Fin 4}(X − a_i)`（`a_i` 互异）时：

* `AQ_quartic_split_eq_zero`：`φ ≠ 1`、`n ≥ 4` 时 `A_n = 0`
  （S2 的 `AQ_kummer_split_eq_zero`，`|s| = 4`）；
* `ZKserG_eq_ratio_cubic_split_quartic`：三次 L 的 zeta 闭式
  `exp(ΣN_r u^r/r) = ∏_{φ≠1}(1+A_1u+A_2u²+A_3u³)·(1−u)⁻¹·(1−qu)⁻¹`。

配合 S6b/S6c，分裂四次的 zeta 分子（三次 L）已完全显式；其零点临界线
只差上界 `‖α_i‖ ≤ √q`（缺口 2）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **分裂四次的 Euler 系数消失**：`n ≥ 4`、`φ ≠ 1` 时 `A_n = 0`。 -/
theorem AQ_quartic_split_eq_zero (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1)
    {a : Fin 4 → k} (ha : Function.Injective a) {n : ℕ} (hn : 4 ≤ n) :
    AQ (kummerRes φ (∏ i, (Polynomial.X - Polynomial.C (a i)))) n = 0 := by
  classical
  set s : Finset k := Finset.univ.image a with hsdef
  have hcard : s.card = 4 := by
    rw [hsdef, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hD : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i)))
      = ∏ x ∈ s, (Polynomial.X - Polynomial.C x) := by
    rw [hsdef, Finset.prod_image (fun x _ y _ h => ha h)]
  have hne : s.Nonempty := ⟨a 0, by
    rw [hsdef]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hDdeg : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i))).natDegree = 4 := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero (a i))]
    simp [Finset.card_univ, Fintype.card_fin]
  have h := AQ_kummer_split_eq_zero (s := s) hne φ hφ1 hD (hcard ▸ hn)
  change AQ (fun f => kummerChar φ
    (f.resultant (∏ i, (Polynomial.X - Polynomial.C (a i))))) n = 0
  simpa only [hDdeg] using h

/-- **分裂四次的 zeta 闭式**（三次 L 分子）。 -/
theorem ZKserG_eq_ratio_cubic_split_quartic {a : Fin 4 → k}
    (ha : Function.Injective a) :
    ZKserG (k := k) (m := 3) (∏ i, (Polynomial.X - Polynomial.C (a i)))
      = ZratCubic (k := k) (m := 3) (∏ i, (Polynomial.X - Polynomial.C (a i))) := by
  classical
  have hDdeg : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (a i))).natDegree = 4 := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero (a i))]
    simp [Finset.card_univ, Fintype.card_fin]
  refine ZKserG_eq_ratio_cubic _ (by rw [hDdeg]; norm_num) ?_
  intro φ hφ n hn
  rw [sK, Finset.mem_erase] at hφ
  obtain ⟨hne, -⟩ := hφ
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  exact AQ_quartic_split_eq_zero φ.1 hφ1 ha hn

end Kummer
end FormalDerivativeRiemann
