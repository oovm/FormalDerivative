import FormalDerivativeSchanuel.Positive.CarlitzLogGen

/-!
# Carlitz 指数与对数的 `F_q`-线性（25 号 · 下一层·模结构）

在 `k∞ = F((u))`、`q = #F` 上：

* **Frobenius 固定有限域**：`(c : F)` 视为 `k∞` 的元素满足 `c^{q^n} = c`；
* **`e_C` 的 `F_q`-线性**：对一切 `z ∈ k∞`，`e_C(c·z) = c·e_C(z)`；
* **`log_C` 的 `F_q`-线性**：在收敛球 `v(z) = exp m`、`m ≤ 1` 上，
  `log_C(c·z) = c·log_C(z)`。

与已有的加性 `e_C(z+w)=e_C(z)+e_C(w)` 一起，给出 `e_C` 的 `F_q`-线性
（Carlitz 模 `G_a` 的模结构）；这也是蓝图下一层（Carlitz 对数代数独立性）的输入。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- **Frobenius 固定有限域元素**：`(algebraMap c)^{q^n} = algebraMap c`。 -/
theorem algebraMap_pow_card_pow (c : F) (n : ℕ) :
    (algebraMap F (LaurentSeries F) c) ^ (Fintype.card F ^ n)
      = algebraMap F (LaurentSeries F) c := by
  rw [← map_pow]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_mul, ih, FiniteField.pow_card]

/-- **`e_C` 的 `F_q`-线性**：`e_C(c·z) = c·e_C(z)`。 -/
theorem expCarlitzEvalG_smul (c : F) (z : LaurentSeries F) :
    expCarlitzEvalG F (algebraMap F (LaurentSeries F) c * z)
      = algebraMap F (LaurentSeries F) c * expCarlitzEvalG F z := by
  unfold expCarlitzEvalG
  have hterm : (fun n : ℕ =>
        (CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
          * (algebraMap F (LaurentSeries F) c * z) ^ (Fintype.card F ^ n))
      = fun n : ℕ => algebraMap F (LaurentSeries F) c
          * ((CarlitzGen.carlitzDGen (Fintype.card F) (thetaG F) n)⁻¹
            * z ^ (Fintype.card F ^ n)) := by
    funext n
    rw [mul_pow, algebraMap_pow_card_pow F c n]
    ring
  rw [hterm, tsum_mul_left]

/-- **`log_C` 的 `F_q`-线性**：`log_C(c·z) = c·log_C(z)`（作为 `tsum` 恒等式无条件成立）。 -/
theorem logCarlitzEval_smul (c : F) (z : LaurentSeries F) :
    logCarlitzEval F (algebraMap F (LaurentSeries F) c * z)
      = algebraMap F (LaurentSeries F) c * logCarlitzEval F z := by
  unfold logCarlitzEval
  have hterm : (fun n : ℕ => (algebraMap F (LaurentSeries F) c * z) ^ (Fintype.card F ^ n)
        * (carlitzLGen F n)⁻¹)
      = fun n : ℕ => algebraMap F (LaurentSeries F) c
          * (z ^ (Fintype.card F ^ n) * (carlitzLGen F n)⁻¹) := by
    funext n
    rw [mul_pow, algebraMap_pow_card_pow F c n]
    ring
  rw [hterm, tsum_mul_left]

end OmegaGen
end Positive
end FormalDerivativeSchanuel
