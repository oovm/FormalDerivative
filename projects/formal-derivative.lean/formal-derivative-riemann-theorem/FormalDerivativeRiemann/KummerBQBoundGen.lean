import FormalDerivativeRiemann.KummerCharPointBoundGen
import FormalDerivativeRiemann.KummerCubicIrreducibleNorm

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 m 的 Euler 系数一致界（逻辑块 S89）

把 S88 的扩域特征和经 `φ∘N_{K/F}` 与 `sum_kummerChar_norm_eq_BQ` 对齐，
得到固定基域上 `BQ_n(kummerRes φ D)` 的平方根型上界。

本块只处理 `F_{q^n}` 且 `s↦sn` 仍满足同余/阈值条件的子塔；
并不从这些系数界单独宣称 L 多项式所有倒数根模长相等。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 扩域基数 `#K=q^n`。 -/
theorem card_finExt_eq_pow (p n : ℕ) [Fact p.Prime] [CharP F p] [NeZero n] :
    Fintype.card (FiniteField.Extension F p n) = Fintype.card F ^ n := by
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p n,
    ← Nat.card_eq_fintype_card]

/-- `φ∘N` 非平凡（范数在有限域单位群上满射）。 -/
theorem kummerNormCharUnit_ne_one_gen {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] (φ : MulChar Fˣ ℂ) (hφ1 : φ ≠ 1) :
    kummerNormCharUnit (k := F) (K := K) φ ≠ 1 :=
  kummerNormCharUnit_ne_one φ hφ1

/-- 范数特征仍满足相同的阶整除关系。 -/
theorem kummerNormCharUnit_pow_gen {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] (φ : MulChar Fˣ ℂ) {m : ℕ}
    (hφm : φ ^ m = 1) (hm0 : 0 < m) : kummerNormCharUnit (k := F) (K := K) φ ^ m = 1 := by
  have hmne : m ≠ 0 := hm0.ne'
  apply MulChar.ext'
  intro u
  rw [MulChar.pow_apply' _ hmne u, kummerNormCharUnit_apply]
  have h := DFunLike.congr_fun hφm (Units.map (Algebra.norm F) u)
  rw [MulChar.pow_apply' φ hmne (Units.map (Algebra.norm F) u),
    MulChar.one_apply (Group.isUnit (Units.map (Algebra.norm F) u))] at h
  rw [h]
  exact (MulChar.one_apply (Group.isUnit u)).symm

/-- 平方根与自然数幂交换。 -/
theorem sqrt_pow_eq (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    Real.sqrt (q ^ n) = Real.sqrt q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hq n), ih, pow_succ]

/-- **固定基域上的 `BQ_n` 一致界**。

在 `s=Lk` 的偶数子塔上，对任意 `n≥1`，取 `s_n=sn`、`k_n=kn`、`r=2L`。
误差系数与 `n` 无关，仅增长为 `(√q)^n`。 -/
theorem BQ_kummerRes_le_sqrt_gen
    {m d g Ag s k : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1))
    (hcop : Nat.Coprime p m) (hL : 0 < Nat.totient m)
    (hs : s = Nat.totient m * k) (hk : 2 ≤ k)
    (hgpow : g ≤ p ^ (s - 2 * Nat.totient m))
    (hcard : Fintype.card F = p ^ (2 * s))
    {φ : MulChar Fˣ ℂ} (hφm : φ ^ m = 1) (hφ1 : φ ≠ 1) :
    ∀ n : ℕ, 1 ≤ n →
      ‖BQ (kummerRes φ D) n‖
        ≤ 2 * (((((m - 1) * d + m * g) * p ^ (2 * Nat.totient m) + 1 : ℕ) : ℝ))
            * Real.sqrt (Fintype.card F) ^ n + 2 * d := by
  intro n hn
  classical
  haveI : NeZero n := ⟨by omega⟩
  let K := FiniteField.Extension F p n
  have hcardK : Fintype.card K = Fintype.card F ^ n := card_finExt_eq_pow p n
  have hcardK2 : Fintype.card K = p ^ (2 * (s * n)) := by
    rw [hcardK, hcard, ← pow_mul]
    congr 1
    ring
  have hsn : s * n = Nat.totient m * (k * n) := by
    rw [hs]; ring
  have hkn : 2 ≤ k * n := by nlinarith
  have hgpowK : g ≤ p ^ (s * n - 2 * Nat.totient m) := by
    have hle : s - 2 * Nat.totient m ≤ s * n - 2 * Nat.totient m := by
      have hsr : 2 * Nat.totient m ≤ s := by
        rw [hs]; nlinarith
      have hsnle : s ≤ s * n := Nat.le_mul_of_pos_right s (by omega)
      omega
    exact hgpow.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle)
  let ψ : Xm K m := ⟨kummerNormCharUnit (k := F) (K := K) φ,
    kummerNormCharUnit_pow_gen φ hφm (by omega)⟩
  have hψne : ψ ≠ 1 := by
    intro h
    exact kummerNormCharUnit_ne_one_gen φ hφ1 (congrArg Subtype.val h)
  have hDK : (D.map (algebraMap F K)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hD]
  have hchar := kummerSsum_le_sqrt_of_tower_multiple (F := K) p hDK hd1 hco hm
    hg hg1 hAg hcop hL hsn hkn hgpowK hcardK2 ψ hψne
  have hBQ : (∑ x : K, kummerChar φ (Algebra.norm F (aeval x D)))
      = BQ (kummerRes φ D) n :=
    sum_kummerChar_norm_eq_BQ (k := F) (K := K) φ D n hn hcardK
  have hsum : kummerSsum (D.map (algebraMap F K)) ψ
      = ∑ x : K, kummerChar φ (Algebra.norm F (aeval x D)) := by
    unfold kummerSsum
    apply Finset.sum_congr rfl
    intro x _
    rw [Polynomial.eval_map_algebraMap]
    change kummerChar (kummerNormCharUnit (k := F) (K := K) φ) (aeval x D)
      = kummerChar φ (Algebra.norm F (aeval x D))
    rw [kummerChar_kummerNormCharUnit, kummerNormChar_apply]
  rw [hsum] at hchar
  rw [hBQ] at hchar
  have hsqrtK : Real.sqrt (Fintype.card K) = Real.sqrt (Fintype.card F) ^ n := by
    rw [hcardK]
    have hcast : ((Fintype.card F ^ n : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ n := by
      norm_cast
    rw [hcast]
    exact sqrt_pow_eq _ (Nat.cast_nonneg _) n
  rw [hsqrtK] at hchar
  exact hchar

end Kummer
end FormalDerivativeRiemann
