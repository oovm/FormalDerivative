import FormalDerivativeSchanuel.Positive.CarlitzLogFuncEq
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Carlitz 指数与对数的形式导数（25 号 · 下一层·形式导数）

在 `k∞ = F((u))`、`q = p^f = #F` 上，用幂级数的形式导数证明

* `e_C'(X) = 1`，`log_C'(X) = 1`。

理由：两者都只有 `q` 的幂次项，`[X^{q^k}]` 在求导后乘上 `q^k`，而 `q^k = p^{fk}`
在特征 `p` 中为零（`k ≥ 1`）；`X^0` 项对导数无贡献，`X^1` 项系数为 `1`。

这正是「线性化级数 + 导数 1」论证（复合逆 `e_C(log_C z) = z`）的导数输入，
也呼应项目「形式导数」主题。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter Polynomial
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- 特征 `p` 中 `q^k = p^{fk}` 的像为零（`k ≥ 1`）。 -/
theorem card_pow_cast_eq_zero (p f : ℕ) [Fact p.Prime] [CharP (LaurentSeries F) p]
    (hcard : Fintype.card F = p ^ f) {k : ℕ} (hk : k ≠ 0) :
    ((((Fintype.card F) ^ k : ℕ)) : LaurentSeries F) = 0 := by
  have hq : (Fintype.card F) ^ k = p ^ (f * k) := by rw [hcard, ← pow_mul]
  have hfk : f * k ≠ 0 := by
    have := two_le_card F
    have hf : f ≠ 0 := by
      intro hf0
      rw [hf0, pow_zero] at hcard
      omega
    exact Nat.mul_ne_zero hf hk
  have hsplit : f * k = (f * k - 1) + 1 := by omega
  rw [hq, hsplit, pow_succ, Nat.cast_mul, CharP.cast_eq_zero (LaurentSeries F) p, mul_zero]

/-- **`log_C` 的形式导数为 `1`**。 -/
theorem derivative_logCarlitzSeries (p f : ℕ) [Fact p.Prime] [CharP (LaurentSeries F) p]
    (hcard : Fintype.card F = p ^ f) :
    (PowerSeries.derivative (R := LaurentSeries F)) (logCarlitzSeries F) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative]
  by_cases h : ∃ k, n + 1 = Fintype.card F ^ k
  · obtain ⟨k, hk⟩ := h
    rw [hk, coeff_logCarlitzSeries_pow F k]
    by_cases hk0 : k = 0
    · subst hk0
      rw [pow_zero] at hk
      have hn : n = 0 := by omega
      subst hn
      rw [carlitzLGen_zero, inv_one, Nat.cast_zero, zero_add, one_mul,
        PowerSeries.coeff_one, if_pos rfl]
    · have hzero := card_pow_cast_eq_zero F p f hcard hk0
      rw [← Nat.cast_one, ← Nat.cast_add, hk, hzero, mul_zero,
        PowerSeries.coeff_one, if_neg]
      have hq2 : 2 ≤ Fintype.card F ^ k := by
        calc 2 ≤ Fintype.card F := two_le_card F
          _ ≤ Fintype.card F ^ k := Nat.le_self_pow (by omega : k ≠ 0) _
      omega
  · rw [coeff_logCarlitzSeries_not_pow F (n + 1) (fun k hk => h ⟨k, hk⟩), zero_mul,
      PowerSeries.coeff_one, if_neg]
    intro hn0
    exact h ⟨0, by rw [hn0]; simp⟩

/-- **`e_C` 的形式导数为 `1`**。 -/
theorem derivative_expCarlitzGenG (p f : ℕ) [Fact p.Prime] [CharP (LaurentSeries F) p]
    (hcard : Fintype.card F = p ^ f) :
    (PowerSeries.derivative (R := LaurentSeries F))
      (CarlitzGen.expCarlitzGen (Fintype.card F) (by have := two_le_card F; omega) (thetaG F))
      = 1 := by
  have hq1 : 1 < Fintype.card F := by have := two_le_card F; omega
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative]
  by_cases h : ∃ k, n + 1 = Fintype.card F ^ k
  · obtain ⟨k, hk⟩ := h
    rw [hk, CarlitzGen.coeff_expCarlitzGen_pow (Fintype.card F) hq1 (thetaG F) k]
    by_cases hk0 : k = 0
    · subst hk0
      rw [pow_zero] at hk
      have hn : n = 0 := by omega
      subst hn
      rw [CarlitzGen.carlitzDGen_zero, inv_one, Nat.cast_zero, zero_add, one_mul,
        PowerSeries.coeff_one, if_pos rfl]
    · have hzero := card_pow_cast_eq_zero F p f hcard hk0
      rw [← Nat.cast_one, ← Nat.cast_add, hk, hzero, mul_zero,
        PowerSeries.coeff_one, if_neg]
      have hq2 : 2 ≤ Fintype.card F ^ k := by
        calc 2 ≤ Fintype.card F := two_le_card F
          _ ≤ Fintype.card F ^ k := Nat.le_self_pow (by omega : k ≠ 0) _
      omega
  · rw [CarlitzGen.coeff_expCarlitzGen_not_pow (Fintype.card F) hq1 (thetaG F) (n + 1)
        (fun k hk => h ⟨k, hk⟩), zero_mul, PowerSeries.coeff_one, if_neg]
    intro hn0
    exact h ⟨0, by rw [hn0]; simp⟩

end OmegaGen
end Positive
end FormalDerivativeSchanuel
