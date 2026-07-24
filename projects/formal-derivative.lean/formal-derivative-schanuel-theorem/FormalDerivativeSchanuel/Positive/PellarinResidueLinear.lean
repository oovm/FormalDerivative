import FormalDerivativeSchanuel.Positive.PellarinPoles
import FormalDerivativeSchanuel.Positive.ResidueLinearElimination
import FormalDerivativeSchanuel.Positive.CarlitzBinaryInstanceG

/-!
# 一般极点留数的线性组合

若 `d_i ∈ F_q[t]`，则 `d_i^{q^n}(θ)` 与 `d_i(θ)^{q^n}` 相同，并且
`d_i(θ^{q^n})=d_i(θ)^{q^n}`。因此把这些系数代入第 `n` 个极点的留数和后，
所得表达式是 `(Σ_i d_i(θ) log_C β_i)^{q^n}` 的公共标量倍。

本文件只处理已经求出的留数核与无穷级数；从函数的有限极点性推出留数关系本身
属于另一个亚纯函数层，不在这里假定为已证明。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinResidueLinear

open Finset
open OmegaGen
open Polynomial

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 有限域元素被 q 的任意次幂 Frobenius 固定。 -/
theorem pow_card_pow_eq_self (a : F) (n : ℕ) :
    a ^ (Fintype.card F ^ n) = a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_mul, ih, FiniteField.pow_card]

/-- `F_q[t]` 的系数在 q-Frobenius 下不动。 -/
theorem eval_pow_card_eq (hcard : Fintype.card F = p ^ f)
    (d : F[X]) (x : LaurentSeries F) (n : ℕ) :
    (Polynomial.aeval x d) ^ (Fintype.card F ^ n) =
      Polynomial.aeval (x ^ (Fintype.card F ^ n)) d := by
  have hq : Fintype.card F ^ n = p ^ (f * n) := by rw [hcard, pow_mul]
  have hadd (u v : LaurentSeries F) :
      (u + v) ^ (Fintype.card F ^ n) =
        u ^ (Fintype.card F ^ n) + v ^ (Fintype.card F ^ n) := by
    rw [hq, add_pow_char_pow]
  induction d using Polynomial.induction_on' with
  | add d₁ d₂ hd₁ hd₂ =>
      rw [map_add, map_add, hadd, hd₁, hd₂]
  | monomial j a =>
      simp only [Polynomial.aeval_monomial]
      rw [mul_pow]
      have ha : algebraMap F (LaurentSeries F) a ^ (Fintype.card F ^ n) =
          algebraMap F (LaurentSeries F) a := by
        rw [← map_pow, pow_card_pow_eq_self F a n]
      rw [ha, ← pow_mul, ← pow_mul]
      exact congrArg (fun e : ℕ => algebraMap F (LaurentSeries F) a * x ^ e)
        (Nat.mul_comm j (Fintype.card F ^ n))

/-- 特别地，`d(θ)^{q^n}=d(θ^{q^n})`。 -/
theorem eval_theta_pow_card_eq (hcard : Fintype.card F = p ^ f)
    (d : F[X]) (n : ℕ) :
    (Polynomial.aeval (thetaG F) d) ^ (Fintype.card F ^ n) =
      Polynomial.aeval ((thetaG F) ^ (Fintype.card F ^ n)) d :=
  eval_pow_card_eq F p f hcard d (thetaG F) n

/-- 线性组合的留数和等于公共因子乘以 `(Σ_i d_i(θ)log_Cβ_i)^{q^n}`。 -/
theorem sum_residueTerm_eq (hcard : Fintype.card F = p ^ f)
    (n : ℕ) (d : ι → F[X]) (β : ι → LaurentSeries F)
    (hβ : ∀ i, ∃ m : ℤ, Valued.v (β i) = WithZero.exp m ∧ m ≤ 1)
    (hsum : ∀ i, Summable (fun k => poleResidueTerm F n k (β i))) :
    ∑' k, ∑ i, Polynomial.aeval (thetaG F) (d i) ^ (Fintype.card F ^ n) *
        poleResidueTerm F n k (β i) =
      (-1 : LaurentSeries F) ^ n * (polePrefix F n)⁻¹ *
        (∑ i, Polynomial.aeval (thetaG F) (d i) * logCarlitzEval F (β i)) ^
          (Fintype.card F ^ n) := by
  have hlog (i : ι) : ∃ m : ℤ, Valued.v (β i) = WithZero.exp m ∧ m ≤ 1 := hβ i
  choose m hm hm1 using hlog
  have htsum (i : ι) := tsum_poleResidueTerm_eq F p f hcard n (hm i) (hm1 i)
  have hq : Fintype.card F ^ n = p ^ (f * n) := by rw [hcard, pow_mul]
  have hpow : (∑ i, aeval (thetaG F) (d i) * logCarlitzEval F (β i)) ^
      (Fintype.card F ^ n) =
      ∑ i, (aeval (thetaG F) (d i) ^ (Fintype.card F ^ n) *
        logCarlitzEval F (β i) ^ (Fintype.card F ^ n)) := by
    rw [hq, sum_pow_char_pow]
    apply sum_congr rfl
    intro i _
    rw [mul_pow, ← hq]
  rw [hpow, Finset.mul_sum]
  have hsumc (i : ι) : Summable (fun k => aeval (thetaG F) (d i) ^ (Fintype.card F ^ n) *
      poleResidueTerm F n k (β i)) := (hsum i).mul_left _
  have hswap : (∑' k, ∑ i, aeval (thetaG F) (d i) ^ (Fintype.card F ^ n) *
        poleResidueTerm F n k (β i)) =
      ∑ i, ∑' k, aeval (thetaG F) (d i) ^ (Fintype.card F ^ n) *
        poleResidueTerm F n k (β i) := by
    simpa using
      (Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hsumc i))
  rw [hswap]
  apply sum_congr rfl
  intro i _
  rw [tsum_mul_left, htsum]
  ring

/-- **极点消元的最后一步**：若第 `n` 个极点的所有留数项之和为零，
则点值 Carlitz 对数满足 `Σ d_i(θ) log_C β_i = 0`。
这里的输入正是将来由亚纯函数留数定理提供的关系。 -/
theorem sum_mul_log_eq_zero_of_pole_tsum_eq_zero (hcard : Fintype.card F = p ^ f)
    (n : ℕ) (d : ι → F[X]) (β : ι → LaurentSeries F)
    (hβ : ∀ i, ∃ m : ℤ, Valued.v (β i) = WithZero.exp m ∧ m ≤ 1)
    (hsum : ∀ i, Summable (fun k => poleResidueTerm F n k (β i)))
    (hres : ∑' k, ∑ i, aeval (thetaG F) (d i) ^ (Fintype.card F ^ n) *
        poleResidueTerm F n k (β i) = 0) :
    ∑ i, aeval (thetaG F) (d i) * logCarlitzEval F (β i) = 0 := by
  rw [sum_residueTerm_eq F p f hcard n d β hβ hsum] at hres
  have hpref : (-1 : LaurentSeries F) ^ n * (polePrefix F n)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (inv_ne_zero (polePrefix_ne_zero F n))
  have hpow : (∑ i, aeval (thetaG F) (d i) * logCarlitzEval F (β i)) ^
      (Fintype.card F ^ n) = 0 := (mul_eq_zero.mp hres).resolve_left hpref
  exact eq_zero_of_pow_eq_zero hpow

/-- 若至少一个多项式系数非零且 `θ` 超越，则至少一个点值系数非零。 -/
theorem exists_aeval_theta_ne_zero_of_exists_polynomial_ne_zero
    (ht : Transcendental F (thetaG F)) (d : ι → F[X])
    (hne : ∃ i, d i ≠ 0) :
    ∃ i, aeval (thetaG F) (d i) ≠ 0 := by
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, fun hzero => hi ?_⟩
  exact (transcendental_iff.mp ht) (d i) hzero

/-- 多项式在 `θ` 处的值属于 `k=F(θ)`。 -/
theorem aeval_theta_mem_adjoin (d : F[X]) :
    aeval (thetaG F) d ∈
      IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)) := by
  induction d using Polynomial.induction_on' with
  | add d₁ d₂ hd₁ hd₂ => rw [map_add]; exact add_mem hd₁ hd₂
  | monomial j a =>
      simp only [aeval_monomial]
      exact mul_mem
        (IntermediateField.algebraMap_mem _ a)
        (pow_mem (IntermediateField.subset_adjoin F _ (Set.mem_singleton _)) j)

/-- 极点消元输出的 `k`-系数向量非零，可直接用于 `k`-线性无关性。 -/
theorem exists_aeval_theta_ne_zero_and_mem_adjoin (d : ι → F[X])
    (hne : ∃ i, d i ≠ 0) :
    ∃ i, aeval (thetaG F) (d i) ≠ 0 ∧
      aeval (thetaG F) (d i) ∈
        IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)) := by
  obtain ⟨i, hi⟩ := exists_aeval_theta_ne_zero_of_exists_polynomial_ne_zero
    F (transcendental_thetaG (F' := F)) d hne
  exact ⟨i, hi, aeval_theta_mem_adjoin F (d i)⟩

/-- 极点消失与非零多项式系数合成完整的非平凡 \(K\)-线性关系。 -/
theorem exists_nontrivial_log_relation_of_pole_tsum_eq_zero
    (hcard : Fintype.card F = p ^ f)
    (n : ℕ) (d : ι → F[X]) (β : ι → LaurentSeries F)
    (hβ : ∀ i, ∃ m : ℤ, Valued.v (β i) = WithZero.exp m ∧ m ≤ 1)
    (hsum : ∀ i, Summable (fun k => poleResidueTerm F n k (β i)))
    (hne : ∃ i, d i ≠ 0)
    (hres : ∑' k, ∑ i, aeval (thetaG F) (d i) ^ (Fintype.card F ^ n) *
        poleResidueTerm F n k (β i) = 0) :
    ∃ c : ι → LaurentSeries F,
      (∀ i, c i ∈ IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F))) ∧
      (∃ i, c i ≠ 0) ∧ ∑ i, c i * logCarlitzEval F (β i) = 0 := by
  have hrel := sum_mul_log_eq_zero_of_pole_tsum_eq_zero F p f hcard n d β hβ hsum hres
  obtain ⟨i, hi, _hmem⟩ := exists_aeval_theta_ne_zero_and_mem_adjoin F d hne
  refine ⟨fun i => aeval (thetaG F) (d i), fun i => aeval_theta_mem_adjoin F (d i),
    ⟨i, hi⟩, hrel⟩

end PellarinResidueLinear
end Positive
end FormalDerivativeSchanuel
