import FormalDerivativeSchanuel.Positive.CarlitzLogFuncEq

/-!
# Carlitz 对数在单位球上的加性（25 号 · 下一层·模结构）

在 `k∞ = F((u))`、`q = #F` 上：

* `log_C(0) = 0`；
* 单位球 `v(z) ≤ exp 1` 上 `log_C` 的和式无条件给出
  `log_C(z + w) = log_C(z) + log_C(w)`（`z + w` 是否在球内不影响恒等式成立）；
* 于是（与 `F_q`-线性一起）`log_C` 是 `F_q`-线性的，且 `log_C(−z) = −log_C(z)`。

与 `e_C` 的加性、`F_q`-线性、函数方程合起来，Carlitz 模在指数与对数求值层
的结构完整。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- `log_C(0) = 0`。 -/
theorem logCarlitzEval_zero : logCarlitzEval F 0 = 0 := by
  unfold logCarlitzEval
  have hzero : (fun n : ℕ =>
      (0 : LaurentSeries F) ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹)
      = fun _ => (0 : LaurentSeries F) := by
    funext n
    rw [zero_pow (pow_pos (by have := two_le_card F; omega) n).ne', zero_mul]
  rw [hzero]
  exact tsum_zero

/-- 单位球 `v z ≤ exp 1` 上的可和性。 -/
theorem summable_logCarlitzEval_of_le {z : LaurentSeries F}
    (h : Valued.v z ≤ WithZero.exp 1) :
    Summable (fun n : ℕ => z ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hzero : (fun n : ℕ =>
        (0 : LaurentSeries F) ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹)
        = fun _ => (0 : LaurentSeries F) := by
      funext n
      rw [zero_pow (pow_pos (by have := two_le_card F; omega) n).ne', zero_mul]
    rw [hzero]
    exact summable_zero
  · have hvne : Valued.v z ≠ 0 := by
      intro h0
      exact hz ((Valuation.zero_iff _).mp h0)
    obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log (Valued.v z), (WithZero.exp_log hvne).symm⟩
    have hm1 : m ≤ 1 := by
      have h' : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 1 := hm ▸ h
      exact WithZero.exp_le_exp.mp h'
    exact summable_logCarlitzEval F hm hm1

/-- **对数在单位球上的加性**：`log_C(z+w) = log_C z + log_C w`。 -/
theorem logCarlitzEval_add (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {z w : LaurentSeries F}
    (hz : Valued.v z ≤ WithZero.exp 1) (hw : Valued.v w ≤ WithZero.exp 1) :
    logCarlitzEval F (z + w) = logCarlitzEval F z + logCarlitzEval F w := by
  have hsumz := summable_logCarlitzEval_of_le F hz
  have hsumw := summable_logCarlitzEval_of_le F hw
  unfold logCarlitzEval
  rw [show (fun n : ℕ => (z + w) ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹)
      = (fun n : ℕ => z ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹
          + w ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) from by
    funext n
    have hq : (Fintype.card F) ^ n = p ^ (f * n) := by
      rw [hcard, ← pow_mul]
    rw [hq, add_pow_char_pow]
    ring]
  exact Summable.tsum_add hsumz hsumw

/-- `log_C(−z) = −log_C(z)`（由 `F_q`-线性）。 -/
theorem logCarlitzEval_neg (z : LaurentSeries F) :
    logCarlitzEval F (-z) = -logCarlitzEval F z := by
  have h := logCarlitzEval_smul F (-1) z
  rw [map_neg, map_one, neg_one_mul] at h
  simpa using h

end OmegaGen
end Positive
end FormalDerivativeSchanuel
