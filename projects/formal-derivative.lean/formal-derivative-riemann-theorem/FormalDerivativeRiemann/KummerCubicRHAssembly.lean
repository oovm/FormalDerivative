import FormalDerivativeRiemann.KummerCubicBQBound
import FormalDerivativeRiemann.KummerPowerSumBound
import FormalDerivativeRiemann.KummerZetaMonicGen
import FormalDerivativeRiemann.KummerQuarticIrreducible
import FormalDerivativeRiemann.BombieriTower

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 扭 L 的四次 RH 装配（逻辑块 S9c）

设 `#F = p^{6k}`、`p ≡ 1 (mod 3)`、`D` 首一四次、`φ` 非平凡三次特征，
首项系数 `‖A_3‖ = q^{3/2}`（S7 已对分裂/不可约四次给出）。

则 `L_φ` 的每个零点满足 `‖u‖² = q⁻¹`，且 `u = q^{-s}` 时 `Re s = 1/2`。

装配：`BQ_le_sqrt`（S9b）⇒ 幂和界 ⇒ 逐根上界（S6h）
⇒ `LpolyGenR_root_normSq_of_quartic_upper`（S7d）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **四次 Kummer L 的 RH（BQ 界形式）**：零点 `‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_quartic_of_BQ {D : F[X]} (hD : D.Monic)
    (hdeg : D.natDegree = 4)
    (p k : ℕ) [Fact p.Prime] [CharP F p] (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k))
    {φ : Xm F 3} (hφ1 : φ.1 ≠ 1)
    (hlead : ‖AQ (kummerRes φ.1 D) 3‖ = (Real.sqrt (Fintype.card F)) ^ 3)
    {u : ℂ} (hu : (LpolyGenR φ D 4).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  have hDpos : 0 < D.natDegree := by
    rw [hdeg]
    norm_num
  -- 消失性 `A_n = 0 (n ≥ 4)`
  have hvan : ∀ n : ℕ, 4 ≤ n → AQ (kummerRes φ.1 D) n = 0 := by
    intro n hn
    exact AQ_eq_zero_of_monic_of_mod hφ1 hφ3 hD hdeg (by norm_num) (by norm_num) hn
  -- `BQ_n` 的 `C(√q)^n` 界
  have hB : ∀ n : ℕ, 1 ≤ n →
      ‖BQ (kummerRes φ.1 D) n‖ ≤ (3 * p + 5) * Real.sqrt (Fintype.card F) ^ n := by
    intro n hn
    have h1 := BQ_le_sqrt (D := D) hdeg p k hp1 hk hcard hφ3 hφ1 n hn
    have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) ^ n := by
      calc (1 : ℝ) = 1 ^ n := (one_pow n).symm
        _ ≤ Real.sqrt (Fintype.card F) ^ n := by
            apply pow_le_pow_left₀
            · norm_num
            · rw [Real.one_le_sqrt]
              exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
    have h4 : (4 : ℝ) ≤ 4 * Real.sqrt (Fintype.card F) ^ n := by linarith
    calc ‖BQ (kummerRes φ.1 D) n‖
        ≤ (3 * p + 1) * Real.sqrt (Fintype.card F) ^ n + 4 := h1
      _ ≤ (3 * p + 1) * Real.sqrt (Fintype.card F) ^ n
            + 4 * Real.sqrt (Fintype.card F) ^ n := by nlinarith [h4]
      _ = (3 * p + 5) * Real.sqrt (Fintype.card F) ^ n := by ring
  -- 逐根上界
  have hup : ∀ i, ‖alphaFamK φ D 4 i‖ ≤ Real.sqrt (Fintype.card F) :=
    norm_alphaFamK_le_sqrt_of_powerSum_bound φ D hDpos (by norm_num) (by norm_num)
      hvan (by positivity : (0 : ℝ) ≤ 3 * p + 5)
      (by positivity : (0 : ℝ) ≤ (Fintype.card F : ℝ)) hB
  exact LpolyGenR_root_normSq_of_quartic_upper hφ1 hD hlead hup hu

/-- **四次 Kummer L 的临界线（BQ 界形式）**：`u = q^{-s}` 零点 ⇒ `Re s = 1/2`。 -/
theorem LpolyGenR_critical_line_quartic_of_BQ {D : F[X]} (hD : D.Monic)
    (hdeg : D.natDegree = 4)
    (p k : ℕ) [Fact p.Prime] [CharP F p] (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k))
    {φ : Xm F 3} (hφ1 : φ.1 ≠ 1)
    (hlead : ‖AQ (kummerRes φ.1 D) 3‖ = (Real.sqrt (Fintype.card F)) ^ 3)
    {u s : ℂ} (hu : (LpolyGenR φ D 4).eval u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) :
    s.re = 1 / 2 :=
  critical_line_of_root_normSq (q := (Fintype.card F : ℝ))
    (by exact_mod_cast Fintype.one_lt_card)
    (LpolyGenR_root_normSq_quartic_of_BQ hD hdeg p k hp1 hk hcard hφ1 hlead hu) hs

end Kummer
end FormalDerivativeRiemann
