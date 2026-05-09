import FormalDerivativeRiemann.KummerCubicBaseChangeGen
import FormalDerivativeRiemann.KummerSplitRHGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# 任意次数（`3 ∤ d`）三次 Kummer L 的 RH 装配（逻辑块 S17）

把 S16 的**无条件首项系数**（平方自由首一 `D`、`deg D = d ≡ 1,2 (mod 3)`）
与 S7d 的装配机器推广到任意次数：

* `LpolyGenR_root_normSq_of_upper`：首项系数 `‖A_{d−1}‖ = q^{(d−1)/2}` +
  逐根上界 `‖α_i‖ ≤ √q` ⇒ 每个零点 `‖u‖² = q⁻¹`；
* `LpolyGenR_root_normSq_cubic_squarefree_RH`：任意有限域、任意平方自由首一
  `D`（`deg D = d`、`3 ∤ d`）、非平凡三次特征，在逐根上界输入下 RH；
* `LpolyGenR_critical_line_cubic_squarefree_RH`：临界线形式。

唯一剩余输入是 Bombieri–Stepanov 型逐根上界（一般次数版，S18+）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **任意次数的 RH 装配**：首项系数 `‖A_{d−1}‖ = q^{(d−1)/2}` 与逐根上界
`‖α_i‖ ≤ √q` ⇒ `L` 的每个零点 `‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_of_upper {φ : Xm k 3}
    {D : k[X]} {d : ℕ} (hd2 : 2 ≤ d)
    (hlead : ‖AQ (kummerRes φ.1 D) (d - 1)‖ = (Real.sqrt (Fintype.card k)) ^ (d - 1))
    (hup : ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card k))
    {u : ℂ} (hu : (LpolyGenR φ D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  have hr : 1 ≤ d := by omega
  have hqpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hlen : (RpolyK φ D d).roots.toList.length = d - 1 := by
    rw [Multiset.length_toList, card_roots_RpolyK φ D hr]
  haveI : Nonempty (Fin (RpolyK φ D d).roots.toList.length) :=
    ⟨⟨0, by rw [hlen]; omega⟩⟩
  have hcard : Fintype.card (Fin (RpolyK φ D d).roots.toList.length) = d - 1 := by
    rw [Fintype.card_fin, hlen]
  have hprod : ∏ i, ‖alphaFamK φ D d i‖
      = (Real.sqrt (Fintype.card k)) ^
          Fintype.card (Fin (RpolyK φ D d).roots.toList.length) := by
    rw [prod_norm_alphaFamK, norm_roots_prod_K φ D hr, hlead, hcard]
  refine normSq_eq_inv_of_split_prod hqpos (alphaFamK φ D d) hup hprod ?_
  rw [← eval_eq_prod_alphaFamK φ D hr u]
  exact hu

/-- **任意次数（`3 ∤ d`）的 Kummer L RH（条件形式，逐根上界为唯一输入）**：
任意有限域、任意平方自由首一 `D`（`deg D = d`、`3 ∤ d`）、非平凡三次特征
`φ : Xm k 3`；若所有逆根 `‖α_i‖ ≤ √q`，则 `L` 的每个零点 `‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_cubic_squarefree_RH {D : k[X]} {d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hsf : Squarefree D)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1)
    (hup : ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card k))
    {u : ℂ} (hu : (LpolyGenR φ D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hr : 1 ≤ d := by omega
  have hlt : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hlead : ‖AQ (kummerRes φ.1 D) (d - 1)‖
      = (Real.sqrt (Fintype.card k)) ^ (d - 1) := by
    by_cases h1 : d % 3 = 1
    · exact norm_AQ_leading_of_squarefree_cubic_d1 p hD hdeg hr h1 hsf hφ1
    · have h2 : d % 3 = 2 := by omega
      exact norm_AQ_leading_of_squarefree_cubic_d2 p hD hdeg hr h2 hsf hφ1
  exact LpolyGenR_root_normSq_of_upper hd2 hlead hup hu

/-- **任意次数（`3 ∤ d`）的 Kummer L 临界线（条件形式）**：
`u = q^{-s}` 为零点时 `Re s = 1/2`。 -/
theorem LpolyGenR_critical_line_cubic_squarefree_RH {D : k[X]} {d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hsf : Squarefree D)
    {φ : Xm k 3} (hφ1 : φ.1 ≠ 1)
    (hup : ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card k))
    {u s : ℂ} (hu : (LpolyGenR φ D d).eval u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (LpolyGenR_root_normSq_cubic_squarefree_RH p hD hdeg hd2 hdmod hsf hφ1 hup hu) hs

end Kummer
end FormalDerivativeRiemann
