import FormalDerivativeSchanuel.Positive.OmegaGenValue

/-!
# 一般有限域上的有限层 `Ω_N(t)` 与零点（25 号 · 「验收按所有 q」）

`Ω_N(t) = ∏_{i=1}^{N} (1 − t·u^{q^i}) ∈ k∞[t]`（`q = #F`）在 `t = θ^{q^i}`
（`1 ≤ i ≤ N`）处取零；同时 `Ω_N(θ) = ω_N`（`OmegaGenValue.omegaPartG`），
把多项式层与点值层接起来。

这是 q=2 版 `Positive.OmegaPoly` 的一般化；后续块将取系数极限得到
`Ω(t) ∈ k∞[[t]]` 并用无穷多零点证明其超越性。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

/-- 有限层 Ω 多项式：`Ω_N(t) = ∏_{i=1}^N (1 − t·u^{q^i})`。 -/
noncomputable def omegaPolyG (F : Type*) [Field F] [Fintype F] (N : ℕ) :
    Polynomial (LaurentSeries F) :=
  ∏ j ∈ Finset.range N,
    (1 - Polynomial.C ((uG F) ^ (Fintype.card F ^ (j + 1))) * Polynomial.X)

/-- **多项式层与点值层一致**：`Ω_N(θ) = ω_N`。 -/
theorem omegaPolyG_eval_theta (F : Type*) [Field F] [Fintype F] (N : ℕ) :
    (omegaPolyG F N).eval (thetaG F) = omegaPartG F N := by
  rw [omegaPolyG, omegaPartG, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_comm]

/-- **零点**：`Ω_N(θ^{q^i}) = 0`（`1 ≤ i ≤ N`）。 -/
theorem omegaPolyG_eval_pow_eq_zero (F : Type*) [Field F] [Fintype F]
    (N i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    (omegaPolyG F N).eval ((thetaG F) ^ (Fintype.card F ^ i)) = 0 := by
  rw [omegaPolyG, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  refine ⟨i - 1, ?_, ?_⟩
  · rw [Finset.mem_range]
    omega
  · rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Nat.sub_add_cancel hi1]
    have h2 : (uG F) ^ (Fintype.card F ^ i) * (thetaG F) ^ (Fintype.card F ^ i) = 1 := by
      rw [← mul_pow, mul_comm (uG F) (thetaG F), thetaG_mul_uG, one_pow]
    rw [h2, sub_self]

end OmegaGen
end Positive
end FormalDerivativeSchanuel
