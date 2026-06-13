import FormalDerivativeSchanuel.Positive.PellarinConvergence
import FormalDerivativeSchanuel.Positive.CarlitzEvalGenFuncEq

/-!
# 第一个无穷极点的留数系数

Pellarin 插值在 `t=θ^q` 有单极点。把第 `i=k+1` 项的奇异因子 `θ^q-t` 剔除后，
其余分母为 `∏_{j=2}^{k+1}(θ^{q^j}-θ^q)`。本文件证明它与 Carlitz 分母的关系：
`∏_{j=2}^{k+1}(θ^{q^j}-θ^q) = (-1)^k * (L_k)^q`。
因此留数级数的第 `k` 项可写成 `β^{q^{k+1}}/(L_k)^q`，符号被完全确定。

这里只处理有限有理恒等式；完整亚纯函数域中的留数算子由后续形式函数层提供，
不把“剔除奇异因子”误称为已经构造了亚纯延拓。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]

/-- 第一极点 `θ^q` 之后的剩余分母，`k=0` 时为空积；
第 `j` 个因子对应 `L_k` 的第 `j+1` 个因子取 q 次幂。 -/
noncomputable def residueDenomFirst (k : ℕ) : LaurentSeries F :=
  ∏ j ∈ Finset.range k,
    ((thetaG F) ^ (Fintype.card F ^ (j + 2)) - (thetaG F) ^ (Fintype.card F))

@[simp]
theorem residueDenomFirst_zero : residueDenomFirst F 0 = 1 := by
  simp [residueDenomFirst]

theorem residueDenomFirst_succ (k : ℕ) :
    residueDenomFirst F (k + 1) = residueDenomFirst F k *
      ((thetaG F) ^ (Fintype.card F ^ (k + 2)) - (thetaG F) ^ (Fintype.card F)) := by
  rw [residueDenomFirst, Finset.prod_range_succ, residueDenomFirst]

/-- `(θ-θ^{q^{j+1}})^q = θ^q-θ^{q^{j+2}}`。 -/
theorem theta_sub_pow_pow_card (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hcard : Fintype.card F = p ^ f) (j : ℕ) :
    (thetaG F - (thetaG F) ^ (Fintype.card F ^ (j + 1))) ^ Fintype.card F =
      (thetaG F) ^ Fintype.card F - (thetaG F) ^ (Fintype.card F ^ (j + 2)) := by
  rw [hcard, sub_pow_char_pow, ← pow_mul]
  have hpow : (p ^ f) ^ (j + 1) * p ^ f = (p ^ f) ^ (j + 2) := by
    rw [← pow_succ]
  rw [hpow]

/-- **剩余分母恒等式**：`D_res,k = (-1)^k L_k^q`。 -/
theorem residueDenomFirst_eq_neg_one_pow_mul_carlitzLGen_pow
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hcard : Fintype.card F = p ^ f) (k : ℕ) :
    residueDenomFirst F k =
      (-1 : LaurentSeries F) ^ k * carlitzLGen F k ^ Fintype.card F := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [residueDenomFirst_succ, ih, carlitzLGen_succ, mul_pow,
        theta_sub_pow_pow_card F p f hcard k]
      rw [show (thetaG F) ^ Fintype.card F ^ (k + 2) - (thetaG F) ^ Fintype.card F
        = -((thetaG F) ^ Fintype.card F - (thetaG F) ^ Fintype.card F ^ (k + 2)) by ring]
      rw [show (-1 : LaurentSeries F) ^ (k + 1) = (-1) ^ k * (-1) by
        rw [pow_succ]]
      ring

/-- 第 `k+1` 个插值项在第一极点剔除奇异因子并取 `t=θ^q` 后的代数核。
它等于 `-(β^{q^k}/L_k)^q`；整体负号来自 `θ^q-t=-(t-θ^q)` 的留数归一化。 -/
theorem residue_term_first_eq_neg_pow_logCoeff
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hcard : Fintype.card F = p ^ f) (β : LaurentSeries F) (k : ℕ) :
    (-1 : LaurentSeries F) ^ (k + 1) * β ^ (Fintype.card F ^ (k + 1)) *
        (residueDenomFirst F k)⁻¹
      = -(β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹) ^ Fintype.card F := by
  rw [residueDenomFirst_eq_neg_one_pow_mul_carlitzLGen_pow F p f hcard k, mul_inv]
  have hβpow : β ^ (Fintype.card F ^ (k + 1)) = (β ^ (Fintype.card F ^ k)) ^ Fintype.card F := by
    rw [← pow_mul, pow_succ]
  rw [hβpow]
  have hL0 := carlitzLGen_ne_zero F k
  have hLq0 := pow_ne_zero (Fintype.card F) hL0
  have hs0 : (-1 : LaurentSeries F) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show (-1 : LaurentSeries F) ^ (k + 1) = (-1) ^ k * (-1) by rw [pow_succ]]
  rw [← inv_pow]
  have hright : carlitzLGen F k ^ Fintype.card F *
      (β ^ (Fintype.card F ^ k) / carlitzLGen F k) ^ Fintype.card F
      = (β ^ (Fintype.card F ^ k)) ^ Fintype.card F := by
    rw [← mul_pow, mul_div_cancel₀ _ hL0]
  field_simp [hL0, hs0]
  rw [hright]
  have hsignsq : ((-1 : LaurentSeries F) ^ k) ^ 2 = 1 := by
    rw [← pow_mul]
    norm_num
  rw [hsignsq, one_mul]

/-- 第一极点的留数级数（采用上述符号约定）。 -/
noncomputable def firstPoleResidueSeries (β : LaurentSeries F) (k : ℕ) : LaurentSeries F :=
  (β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹) ^ Fintype.card F

/-- `β` 在对数收敛球内时，第一极点留数级数可和。 -/
theorem summable_firstPoleResidueSeries
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {β : LaurentSeries F} {m : ℤ}
    (hm : Valued.v β = WithZero.exp m) (hm1 : m ≤ 1) :
    Summable (firstPoleResidueSeries F β) := by
  have hsum := summable_pow_prime_pow (F := F) (p := p)
    (g := fun k => β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹)
    (summable_logCarlitzEval F hm hm1) f
  convert hsum using 1
  funext k
  unfold firstPoleResidueSeries
  congr 1

/-- **第一极点留数就是 `(log_C β)^q`**（采用本文件的符号约定）。 -/
theorem tsum_firstPoleResidueSeries_eq_pow
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {β : LaurentSeries F} {m : ℤ}
    (hm : Valued.v β = WithZero.exp m) (hm1 : m ≤ 1) :
    (∑' k, firstPoleResidueSeries F β k) = ((logCarlitzEval F β) ^ Fintype.card F) := by
  have htsum := tsum_pow_prime_pow (F := F) (p := p)
    (g := fun k => β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹)
    (summable_logCarlitzEval F hm hm1) f
  have hlhs : (∑' k, firstPoleResidueSeries F β k)
      = ∑' k, (β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹) ^ p ^ f := by
    apply tsum_congr
    intro k
    unfold firstPoleResidueSeries
    congr 1
  rw [hlhs, ← htsum]
  exact congrArg (fun n => logCarlitzEval F β ^ n) hcard.symm

/-- 对数值非零时，第一极点的留数和非零。 -/
theorem tsum_firstPoleResidueSeries_ne_zero
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hcard : Fintype.card F = p ^ f) {β : LaurentSeries F} {m : ℤ}
    (hm : Valued.v β = WithZero.exp m) (hm1 : m ≤ 1)
    (hlog : logCarlitzEval F β ≠ 0) :
    (∑' k, firstPoleResidueSeries F β k) ≠ 0 := by
  rw [tsum_firstPoleResidueSeries_eq_pow F p f hcard hm hm1]
  exact pow_ne_zero _ hlog

/-- `λ₁^q` 非零。 -/
theorem firstPoleResidue_uG_ne_zero
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f) :
    (∑' k, firstPoleResidueSeries F (uG F) k) ≠ 0 := by
  apply tsum_firstPoleResidueSeries_ne_zero F p f hcard
    (m := -1) (v_uG_eq F) (by norm_num)
  exact lamG₁_ne_zero F p f hf hcard

/-- `λ₂^q` 非零。 -/
theorem firstPoleResidue_wG_ne_zero
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f) :
    (∑' k, firstPoleResidueSeries F (wG (F := F)) k) ≠ 0 := by
  apply tsum_firstPoleResidueSeries_ne_zero F p f hcard
    (m := -1) (v_wG_eq F) (by norm_num)
  exact lamG₂_ne_zero F p f hf hcard

end OmegaGen
end Positive
end FormalDerivativeSchanuel
