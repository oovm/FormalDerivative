import FormalDerivativeSchanuel.Positive.PellarinPoles
import FormalDerivativeSchanuel.Positive.CarlitzCoeffTwist

/-!
# 极点留数的线性消元

Pellarin 短证明中，Kubota 下降给出固定系数 `d_i` 的仿射关系。
在第一极点 `θ^q` 处，`L_{β_i}` 的留数是 `(log_C β_i)^q`；
固定系数满足 `d_i^q=d_i`，故留数关系为
`(Σ_i d_i log_C β_i)^q=0`，从而 `Σ_i d_i log_C β_i=0`。

对第 `n` 个一般极点，公共前序因子非零，同样得到 q^{n} 次幂关系。
本文件只证明这一代数消元步骤；从实际亚纯函数与留数算子导出该关系
仍由后续形式函数层负责。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- 第一极点消元：`d_i^q=d_i` 时，`Σd_ilam_i^q=0` 推出 `Σd_ilam_i=0`。 -/
theorem sum_pow_card_eq_zero_of_residue_relation
    (hcard : Fintype.card F = p ^ f) {ι : Type*} [Fintype ι] (d lam : ι → LaurentSeries F)
    (hd : ∀ i, d i ^ Fintype.card F = d i)
    (h : ∑ i, d i * lam i ^ Fintype.card F = 0) :
    ∑ i, d i * lam i = 0 := by
  have hq : Fintype.card F = p ^ f := hcard
  have hpow : (∑ i, d i * lam i) ^ Fintype.card F =
      ∑ i, d i * lam i ^ Fintype.card F := by
    rw [hq, sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, show d i ^ p ^ f = d i by simpa [hq] using hd i]
  have hzero : (∑ i, d i * lam i) ^ Fintype.card F = 0 := by rw [hpow, h]
  exact eq_zero_of_pow_eq_zero hzero

/-- 一般极点的公共前序因子与符号不影响消元。 -/
theorem sum_pow_card_pow_eq_zero_of_pole_relation
    (hcard : Fintype.card F = p ^ f) {ι : Type*} [Fintype ι]
    (n : ℕ) (d lam : ι → LaurentSeries F)
    (hd : ∀ i, d i ^ (Fintype.card F ^ n) = d i)
    (h : ∑ i, d i * lam i ^ (Fintype.card F ^ n) = 0) :
    ∑ i, d i * lam i = 0 := by
  have hq : Fintype.card F = p ^ f := hcard
  have hchar : Fintype.card F ^ n = p ^ (f * n) := by rw [hq, pow_mul]
  have hpow : (∑ i, d i * lam i) ^ (Fintype.card F ^ n) =
      ∑ i, d i * lam i ^ (Fintype.card F ^ n) := by
    rw [hchar, sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, show d i ^ p ^ (f * n) = d i by
      rw [← hchar]; exact hd i]
  have hzero : (∑ i, d i * lam i) ^ (Fintype.card F ^ n) = 0 := by rw [hpow, h]
  exact eq_zero_of_pow_eq_zero hzero

/-- 一般极点的正确系数形式：`d_i` 不必固定，但留数中出现的是 `d_i^{q^n}`。
由 Frobenius 的加性与乘性，整个和正是 `(Σ d_iλ_i)^{q^n}`。 -/
theorem sum_pow_card_pow_eq_zero_of_frobenius_coeff_relation
    (hcard : Fintype.card F = p ^ f) {ι : Type*} [Fintype ι]
    (n : ℕ) (d lam : ι → LaurentSeries F)
    (h : ∑ i, d i ^ (Fintype.card F ^ n) * lam i ^ (Fintype.card F ^ n) = 0) :
    ∑ i, d i * lam i = 0 := by
  have hq : Fintype.card F ^ n = p ^ (f * n) := by rw [hcard, pow_mul]
  have hpow : (∑ i, d i * lam i) ^ (Fintype.card F ^ n) =
      ∑ i, d i ^ (Fintype.card F ^ n) * lam i ^ (Fintype.card F ^ n) := by
    rw [hq, sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, ← hq]
  have hzero : (∑ i, d i * lam i) ^ (Fintype.card F ^ n) = 0 := by rw [hpow, h]
  exact eq_zero_of_pow_eq_zero hzero

/-- 公共非零留数因子不影响 Frobenius 消元。 -/
theorem sum_eq_zero_of_mul_pow_residue_relation
    (hcard : Fintype.card F = p ^ f) {ι : Type*} [Fintype ι]
    (n : ℕ) (a : LaurentSeries F) (ha : a ≠ 0) (d lam : ι → LaurentSeries F)
    (h : a * ∑ i, d i ^ (Fintype.card F ^ n) *
      lam i ^ (Fintype.card F ^ n) = 0) :
    ∑ i, d i * lam i = 0 := by
  apply sum_pow_card_pow_eq_zero_of_frobenius_coeff_relation F p f hcard n d lam
  exact (mul_eq_zero.mp h).resolve_left ha

end OmegaGen

namespace ResidueElimination

open CarlitzCoeffTwist

variable (F : Type*) [Field F] (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- 在 `\bar K` 中，Kubota 固定系数可直接用于第一极点消元。 -/
theorem closed_sum_eq_zero_of_fixed_root_relation
    {ι : Type*} [Fintype ι] (d lam : ι → CoeffAlgebraicClosure F)
    (hd : ∀ i, coeffRootEquiv F p f (d i) = d i)
    (h : ∑ i, d i * lam i ^ p ^ f = 0) :
    ∑ i, d i * lam i = 0 := by
  have hpow : ∀ i, d i ^ p ^ f = d i := fun i =>
    (coeffRootEquiv_fixed_iff_pow_card F p f (d i)).mp (hd i)
  have hsum : (∑ i, d i * lam i) ^ p ^ f = ∑ i, d i * lam i ^ p ^ f := by
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, hpow i]
  have hzero : (∑ i, d i * lam i) ^ p ^ f = 0 := by rw [hsum, h]
  exact eq_zero_of_pow_eq_zero hzero

end ResidueElimination
end Positive
end FormalDerivativeSchanuel
