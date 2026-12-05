import FormalDerivativeSchanuel.Positive.PellarinPoles
import FormalDerivativeSchanuel.Positive.ResidueLinearElimination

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

end PellarinResidueLinear
end Positive
end FormalDerivativeSchanuel
