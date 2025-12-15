import FormalDerivativeSchanuel.Positive.CarlitzBall

/-!
# 缩放范围扩展与 `H = log_C ∘ e_C` 的加性（25 号 · 下一层·复合逆的桥接）

`CarlitzBall` 中的缩放关系只覆盖 `v z ≤ exp(−1)`。本块把它放宽到
`v z ≤ exp 0`：对数函数方程本身允许 `m ≤ 0`，而 `e_C` 保范数把假设原样传给
`e_C z`。于是对任意 `v w ≤ exp 0` 有

`H(θw) = θ·H(w)`，其中 `H = log_C ∘ e_C`。

同时证明 `H` 在闭球 `v ≤ exp 1` 上对加法是线性的：
`H(z+w) = H(z) + H(w)`（`e_C` 与 `log_C` 各自加性拼接）。

这两条是「闭球双侧互逆」与后续周期性论证的直接输入。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- **缩放关系（`m ≤ 0`）**：`v z ≤ exp 0` 时
`log_C(e_C(θz)) = θ·log_C(e_C z)`。 -/
theorem logCarlitzEval_expCarlitzEval_theta_mul_of_nonpos (p f : ℕ) [Fact p.Prime]
    [CharP F p] (hcard : Fintype.card F = p ^ f) {z : LaurentSeries F}
    (hz : Valued.v z ≤ WithZero.exp 0) :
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
    have hm0 : m ≤ 0 := by
      have h' : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≤ WithZero.exp 0 := hm ▸ hz
      exact WithZero.exp_le_exp.mp h'
    have hwe : Valued.v (expCarlitzEvalG F z)
        = (WithZero.exp m : WithZero (Multiplicative ℤ)) :=
      (v_expCarlitzEvalG_eq F hz0 hm (by linarith)).trans hm
    have hwne : expCarlitzEvalG F z ≠ 0 := by
      intro h0
      have hv0 : Valued.v (expCarlitzEvalG F z) = 0 := by rw [h0]; simp
      rw [hwe] at hv0
      exact (ne_of_gt (WithZero.exp_pos (a := m))) hv0
    rw [expCarlitzEvalG_thetaG_mul F p f hcard]
    exact logCarlitzEval_theta_mul_add_pow F p f hcard hwne hwe hm0

/-- **闭球上的加性**：`H(z+w) = H(z) + H(w)`，`H = log_C ∘ e_C`。 -/
theorem logCarlitzEval_expCarlitzEval_add (p f : ℕ) [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {z w : LaurentSeries F}
    (hz : Valued.v z ≤ WithZero.exp 1) (hw : Valued.v w ≤ WithZero.exp 1) :
    logCarlitzEval F (expCarlitzEvalG F (z + w))
      = logCarlitzEval F (expCarlitzEvalG F z)
        + logCarlitzEval F (expCarlitzEvalG F w) := by
  rw [expCarlitzEvalG_add F p f hcard]
  exact logCarlitzEval_add F p f hcard
    (expCarlitzEvalG_mem_ball F hz) (expCarlitzEvalG_mem_ball F hw)

/-- **`H(0) = 0`**。 -/
theorem logCarlitzEval_expCarlitzEval_zero :
    logCarlitzEval F (expCarlitzEvalG F 0) = 0 := by
  rw [expCarlitzEvalG_zero, logCarlitzEval_zero]

end OmegaGen
end Positive
end FormalDerivativeSchanuel
