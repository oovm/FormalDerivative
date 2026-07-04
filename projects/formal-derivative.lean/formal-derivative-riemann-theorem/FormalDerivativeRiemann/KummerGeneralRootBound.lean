import FormalDerivativeRiemann.KummerBQBoundGen
import FormalDerivativeRiemann.KummerPowerSumBound
import FormalDerivativeRiemann.KummerAQVanishingGen
import FormalDerivativeRiemann.KummerThreePointGeneral

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 Kummer 扭 L 的逆根上界（逻辑块 S91）

把 S89 的 Euler 系数界经 Newton 恒等式转成逐逆根上界。
`AQ` 在 `n ≥ d` 的消失由 `gcd(m,d)=1` 保证。

本块只证明 `‖α‖ ≤ √q`。要得到 `‖α‖ = √q`，还需一般次数的
首项系数模长或等价的逆根乘积信息。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **一般互素 Kummer 扭 L 的逐逆根上界**。 -/
theorem norm_alphaFamK_le_sqrt_of_BQ_gen
    {m d g Ag s k : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * k) (hk : 2 ≤ k)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s))
    {φ : Xm F m} (hφ1 : φ ≠ 1) :
    ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card F) := by
  classical
  have hd2 : 2 ≤ d := by
    by_contra h
    have hd_eq : d = 1 := by omega
    rw [hd_eq, Nat.sub_self, mul_zero] at hg
    omega
  have hφm : φ.1 ^ m = 1 := by simpa [kummerSubgroup] using φ.2
  have hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0 :=
    fun n hn => AQ_eq_zero_of_monic_of_coprime hφm (show φ.1 ≠ 1 from fun h => hφ1 (Subtype.ext h))
      hco hDmonic hD hd1 hn
  have hφ1val : φ.1 ≠ 1 := fun h => hφ1 (Subtype.ext h)
  have hB0 := BQ_kummerRes_le_sqrt_gen (D := D) p hD hd1 hco hm hg hg1 hAg
    hcop hL hs hk hgpow hcard hφm hφ1val
  let C0 : ℝ := (((m - 1) * d + m * g) * p ^ (2 * Nat.totient m) + 1 : ℕ)
  have hB : ∀ n : ℕ, 1 ≤ n →
      ‖BQ (kummerRes φ.1 D) n‖
        ≤ (2 * C0 + 2 * (d : ℝ)) * Real.sqrt (Fintype.card F) ^ n := by
    intro n hn
    have hbn := hB0 n hn
    have hsqrt1 : 1 ≤ Real.sqrt (Fintype.card F) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast (Fintype.card_pos (α := F))
    have hpow1 : 1 ≤ Real.sqrt (Fintype.card F) ^ n := one_le_pow₀ hsqrt1
    have hd_nonneg : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
    have hadd : 2 * (d : ℝ) ≤ 2 * (d : ℝ) * Real.sqrt (Fintype.card F) ^ n := by
      nlinarith [mul_nonneg hd_nonneg (sub_nonneg.mpr hpow1)]
    change ‖BQ (kummerRes φ.1 D) n‖ ≤ 2 * C0 * Real.sqrt (Fintype.card F) ^ n + 2 * (d : ℝ) at hbn
    calc
      ‖BQ (kummerRes φ.1 D) n‖
          ≤ 2 * C0 * Real.sqrt (Fintype.card F) ^ n + 2 * (d : ℝ) := hbn
      _ ≤ 2 * C0 * Real.sqrt (Fintype.card F) ^ n
            + 2 * (d : ℝ) * Real.sqrt (Fintype.card F) ^ n := by linarith
      _ = (2 * C0 + 2 * (d : ℝ)) * Real.sqrt (Fintype.card F) ^ n := by ring
  exact norm_alphaFamK_le_sqrt_of_powerSum_bound φ D
    (by rw [hD]; omega) hd1 hd2 hvan
    (by positivity) (by positivity) hB

end Kummer
end FormalDerivativeRiemann
