import FormalDerivativeSchanuel.Positive.CarlitzLogAdd
import FormalDerivativeSchanuel.Positive.CarlitzTangency

/-!
# 单位球的映射性质（25 号 · 下一层·复合逆的桥接）

在 `k∞ = F((u))`、`q = #F` 上：

* **保范数**：单位球内非零元满足 `v(e_C z) = v z`、`v(log_C z) = v z`（切性 + 取 `max`）；
* **像在球内**：`v z ≤ exp 1 ⇒ v(e_C z) ≤ exp 1`；
* **`log_C` 在单位球上单射**（加性 + 非零性）；
* **缩放关系**：`v z ≤ exp(−1)` 时 `log_C(e_C(θz)) = θ·log_C(e_C z)`，
  即 `H = log_C ∘ e_C` 满足 `H(θz) = θ·H(z)`（复合逆论证的关键桥接）。

这些把 `e_C` 的函数方程与 `log_C` 的函数方程在单位球上拼接起来。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- **`e_C` 保范数**：单位球内 `v(e_C z) = v z`。 -/
theorem v_expCarlitzEvalG_eq {z : LaurentSeries F} {m : ℤ}
    (hz : z ≠ 0) (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)))
    (hm1 : m ≤ 1) :
    Valued.v (expCarlitzEvalG F z) = Valued.v z := by
  have hlt := v_expCarlitzEvalG_sub_self_lt F hz hm hm1
  have heq : expCarlitzEvalG F z = z + (expCarlitzEvalG F z - z) := by ring
  have hne : Valued.v z ≠ Valued.v (expCarlitzEvalG F z - z) := by
    intro h
    rw [h] at hlt
    exact lt_irrefl _ hlt
  rw [heq,
    Valuation.map_add_of_distinct_val
      (v := (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))) hne,
    max_eq_left (le_of_lt hlt)]

/-- **`log_C` 保范数**：单位球内 `v(log_C z) = v z`。 -/
theorem v_logCarlitzEval_eq {z : LaurentSeries F} {m : ℤ}
    (hz : z ≠ 0) (hm : Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)))
    (hm1 : m ≤ 1) :
    Valued.v (logCarlitzEval F z) = Valued.v z := by
  have hlt := v_logCarlitzEval_sub_self_lt F hz hm hm1
  have heq : logCarlitzEval F z = z + (logCarlitzEval F z - z) := by ring
  have hne : Valued.v z ≠ Valued.v (logCarlitzEval F z - z) := by
    intro h
    rw [h] at hlt
    exact lt_irrefl _ hlt
  rw [heq,
    Valuation.map_add_of_distinct_val
      (v := (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))) hne,
    max_eq_left (le_of_lt hlt)]

/-- **`e_C` 把单位球映入单位球**。 -/
theorem expCarlitzEvalG_mem_ball {z : LaurentSeries F}
    (h : Valued.v z ≤ WithZero.exp 1) :
    Valued.v (expCarlitzEvalG F z) ≤ WithZero.exp 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [expCarlitzEvalG_zero, map_zero]
    exact zero_le
  · have hvne : Valued.v z ≠ 0 := by
      intro h0
      exact hz ((Valuation.zero_iff _).mp h0)
    obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log (Valued.v z), (WithZero.exp_log hvne).symm⟩
    have hm1 : m ≤ 1 := by
      have h' : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 1 := hm ▸ h
      exact WithZero.exp_le_exp.mp h'
    rw [v_expCarlitzEvalG_eq F hz hm hm1]
    exact h

/-- **`log_C` 在单位球上单射**。 -/
theorem logCarlitzEval_injOn_ball (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {a b : LaurentSeries F}
    (ha : Valued.v a ≤ WithZero.exp 1) (hb : Valued.v b ≤ WithZero.exp 1)
    (h : logCarlitzEval F a = logCarlitzEval F b) : a = b := by
  by_cases hab : a - b = 0
  · exact sub_eq_zero.mp hab
  · exfalso
    have hneg : Valued.v (-b) ≤ WithZero.exp 1 := by
      rwa [Valuation.map_neg]
    have hsub : logCarlitzEval F (a - b) = 0 := by
      rw [sub_eq_add_neg, logCarlitzEval_add F p f hcard ha hneg, logCarlitzEval_neg, h]
      ring
    have hvne : Valued.v (a - b) ≠ 0 := by
      intro h0
      exact hab ((Valuation.zero_iff _).mp h0)
    obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Valued.v (a - b) = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log (Valued.v (a - b)), (WithZero.exp_log hvne).symm⟩
    have hm1 : m ≤ 1 := by
      have h' : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 1 := by
        rw [← hm]
        exact le_trans (Valuation.map_sub _ _ _) (max_le ha hb)
      exact WithZero.exp_le_exp.mp h'
    exact logCarlitzEval_ne_zero_of_mem_ball F hab hm hm1 hsub

/-- **缩放关系**：`v z ≤ exp(−1)` 时 `log_C(e_C(θz)) = θ·log_C(e_C z)`。 -/
theorem logCarlitzEval_expCarlitzEval_theta_mul (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {z : LaurentSeries F}
    (hz : Valued.v z ≤ WithZero.exp (-1)) :
    logCarlitzEval F (expCarlitzEvalG F ((thetaG F) * z))
      = thetaG F * logCarlitzEval F (expCarlitzEvalG F z) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [expCarlitzEvalG_zero, logCarlitzEval_zero]
  · have hvne : Valued.v z ≠ 0 := by
      intro h0
      exact hz0 ((Valuation.zero_iff _).mp h0)
    obtain ⟨m, hm⟩ : ∃ m : ℤ,
        Valued.v z = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      ⟨WithZero.log (Valued.v z), (WithZero.exp_log hvne).symm⟩
    have hm1 : m ≤ -1 := by
      have h' : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1) := hm ▸ hz
      exact WithZero.exp_le_exp.mp h'
    have hwe : Valued.v (expCarlitzEvalG F z)
        = (WithZero.exp m : WithZero (Multiplicative ℤ)) := by
      rw [v_expCarlitzEvalG_eq F hz0 hm (by linarith), hm]
    have hwne : expCarlitzEvalG F z ≠ 0 := by
      intro h0
      have hv0 : Valued.v (expCarlitzEvalG F z) = 0 := by rw [h0]; simp
      rw [hwe] at hv0
      exact (ne_of_gt (WithZero.exp_pos (a := m))) hv0
    rw [expCarlitzEvalG_thetaG_mul F p f hcard]
    exact logCarlitzEval_theta_mul_add_pow F p f hcard hwne hwe (by linarith)

end OmegaGen
end Positive
end FormalDerivativeSchanuel
