import FormalDerivativeRiemann.KummerCubicBQBoundGen
import FormalDerivativeRiemann.KummerCubicRHGen
import FormalDerivativeRiemann.KummerAQVanishingGen
import FormalDerivativeRiemann.KummerCubicBaseChangeGen
import FormalDerivativeRiemann.KummerPowerSumBound

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意次数 Kummer L 的 RH（BQ 界形式，逻辑块 S33）

把 S9c 的 `LpolyGenR_root_normSq_quartic_of_BQ` 从 `deg D = 4` 推广到
任意 `deg D = d`（`3 ∤ d`、`2 ≤ d ≤ p`）：

设 `D` 首一平方自由、`deg D = d`、`#F = p^{6k}`、`p ≡ 1 (mod 3)`、
`φ` 非平凡三次特征。则由 S32 的 Euler 系数界
`‖BQ_n‖ ≤ (2dp+p+1)(√q)^n + d`（并吸收常数项）得到幂和界，
进而逐根上界 `‖α_i‖ ≤ √q`，最终由 S17 的装配得
`L` 的每个零点满足 `‖u‖² = q⁻¹`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **任意次数的 Kummer L RH（BQ 界形式）**：零点 `‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_cubic_squarefree_of_BQ {D : F[X]} {d : ℕ}
    (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hdp : d ≤ p) (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k))
    (hsf : Squarefree D)
    {φ : Xm F 3} (hφ1 : φ.1 ≠ 1)
    {u : ℂ} (hu : (LpolyGenR φ D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  have hDpos : 0 < D.natDegree := by
    rw [hdeg]
    omega
  have hr : 1 ≤ d := by omega
  -- 消失性 `A_n = 0 (n ≥ d)`（分 `d % 3 = 1` / `2`）
  have hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0 := by
    intro n hn
    have hlt : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
    by_cases h1 : d % 3 = 1
    · exact AQ_eq_zero_of_monic_of_mod hφ1 hφ3 hD hdeg hr h1 hn
    · have h2 : d % 3 = 2 := by omega
      exact AQ_eq_zero_of_monic_of_mod_sq hφ1 hφ3 hD hdeg hr h2 hn
  -- `BQ_n` 的 `C(√q)^n` 界（吸收常数项 `d`）
  have hB : ∀ n : ℕ, 1 ≤ n →
      ‖BQ (kummerRes φ.1 D) n‖
        ≤ ((2 * d * p + p + 1 + d : ℕ) : ℝ) * Real.sqrt (Fintype.card F) ^ n := by
    intro n hn
    have h1 := BQ_le_sqrt_gen (D := D) p k hdeg hdmod hd2 hdp hp1 hk hcard hφ3 hφ1 n hn
    have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) ^ n := by
      calc (1 : ℝ) = 1 ^ n := (one_pow n).symm
        _ ≤ Real.sqrt (Fintype.card F) ^ n := by
            apply pow_le_pow_left₀
            · norm_num
            · rw [Real.one_le_sqrt]
              exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
    have hdle : (d : ℝ) ≤ d * Real.sqrt (Fintype.card F) ^ n := by
      have hd0 : (0 : ℝ) ≤ d := by positivity
      nlinarith
    push_cast
    calc ‖BQ (kummerRes φ.1 D) n‖
        ≤ (2 * (d : ℝ) * p + p + 1) * Real.sqrt (Fintype.card F) ^ n + d := h1
      _ ≤ (2 * (d : ℝ) * p + p + 1) * Real.sqrt (Fintype.card F) ^ n
            + d * Real.sqrt (Fintype.card F) ^ n := by linarith
      _ = (2 * (d : ℝ) * p + p + 1 + d) * Real.sqrt (Fintype.card F) ^ n := by ring
  -- 逐根上界
  have hup : ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card F) :=
    norm_alphaFamK_le_sqrt_of_powerSum_bound φ D hDpos hr hd2 hvan
      (by positivity : (0 : ℝ) ≤ ((2 * d * p + p + 1 + d : ℕ) : ℝ))
      (by positivity : (0 : ℝ) ≤ (Fintype.card F : ℝ)) hB
  exact LpolyGenR_root_normSq_cubic_squarefree_RH p hD hdeg hd2 hdmod hsf hφ1 hup hu

/-- **任意次数的 Kummer L 临界线（BQ 界形式）**：`u = q^{-s}` 为零点 ⇒ `Re s = 1/2`。 -/
theorem LpolyGenR_critical_line_cubic_squarefree_of_BQ {D : F[X]} {d : ℕ}
    (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hdp : d ≤ p) (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k))
    (hsf : Squarefree D)
    {φ : Xm F 3} (hφ1 : φ.1 ≠ 1)
    {u s : ℂ} (hu : (LpolyGenR φ D d).eval u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (LpolyGenR_root_normSq_cubic_squarefree_of_BQ p k hD hdeg hd2 hdmod hdp hp1 hk
      hcard hsf hφ1 hu) hs

end Kummer
end FormalDerivativeRiemann
