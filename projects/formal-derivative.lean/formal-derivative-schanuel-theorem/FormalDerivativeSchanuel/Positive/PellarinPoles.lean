import FormalDerivativeSchanuel.Positive.PellarinResidue

/-!
# Pellarin 插值在第 `n` 个极点的留数系数

对 `n ≥ 1`，极点为 `θ^{q^n}`。第 `i=n+k` 项去掉奇异因子 `θ^{q^n}-t` 后，
剩余分母分成之前的有限前缀 `P_n` 和尾部 `T_{n,k}`。本文件证明
`T_{n,k}=(-1)^k L_k^{q^n}`，从而第 `k` 个留数系数为
`(-1)^n/P_n * (β^{q^k}/L_k)^{q^n}`。
在原对数级数可和时，留数级数之和为 `(-1)^n/P_n * (log_C β)^{q^n}`。

与第一极点文件一样，这里证明的是剔除奇异因子后的代数核与收敛级数；
完整亚纯函数域上的留数算子仍由后续形式函数层定义。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- 单步 q-Frobenius 减法公式。 -/
theorem sub_pow_card (hcard : Fintype.card F = p ^ f) (x y : LaurentSeries F) :
    (x - y) ^ Fintype.card F = x ^ Fintype.card F - y ^ Fintype.card F := by
  rw [hcard, sub_pow_char_pow]

/-- 任意 q^n 次 Frobenius：`(θ-θ^{q^r})^{q^n}=θ^{q^n}-θ^{q^{r+n}}`。 -/
theorem theta_sub_pow_pow_card_iterate
    (hcard : Fintype.card F = p ^ f) (n r : ℕ) :
    (thetaG F - (thetaG F) ^ (Fintype.card F ^ r)) ^ (Fintype.card F ^ n) =
      (thetaG F) ^ (Fintype.card F ^ n)
        - (thetaG F) ^ (Fintype.card F ^ (r + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_mul, ih, sub_pow_card F p f hcard]
      have hn : Fintype.card F ^ n * Fintype.card F =
          Fintype.card F ^ (n + 1) := by rw [pow_succ]
      have hrn : Fintype.card F ^ (r + n) * Fintype.card F =
          Fintype.card F ^ (r + (n + 1)) := by
        rw [← pow_succ]
        exact congrArg (fun e : ℕ => Fintype.card F ^ e) (by omega)
      rw [← pow_mul, ← pow_mul, hn, hrn]

/-- 第 n 个极点的前序分母 `P_n`，不依赖尾部指标 k。 -/
noncomputable def polePrefix (n : ℕ) : LaurentSeries F :=
  ∏ j ∈ Finset.range (n - 1),
    ((thetaG F) ^ (Fintype.card F ^ (j + 1))
      - (thetaG F) ^ (Fintype.card F ^ n))

/-- 第 n 个极点的尾部乘积 `T_{n,k}`。 -/
noncomputable def poleTail (n k : ℕ) : LaurentSeries F :=
  ∏ r ∈ Finset.range k,
    ((thetaG F) ^ (Fintype.card F ^ (n + (r + 1)))
      - (thetaG F) ^ (Fintype.card F ^ n))

@[simp]
theorem poleTail_zero (n : ℕ) : poleTail F n 0 = 1 := by
  simp [poleTail]

theorem poleTail_succ (n k : ℕ) :
    poleTail F n (k + 1) = poleTail F n k *
      ((thetaG F) ^ (Fintype.card F ^ (n + (k + 1)))
        - (thetaG F) ^ (Fintype.card F ^ n)) := by
  rw [poleTail, Finset.prod_range_succ, poleTail]

/-- **尾部分母恒等式**：`T_{n,k}=(-1)^k L_k^{q^n}`。 -/
theorem poleTail_eq (hcard : Fintype.card F = p ^ f) (n k : ℕ) :
    poleTail F n k = (-1 : LaurentSeries F) ^ k *
      carlitzLGen F k ^ (Fintype.card F ^ n) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [poleTail_succ, ih, carlitzLGen_succ, mul_pow,
        theta_sub_pow_pow_card_iterate F p f hcard n (k + 1)]
      rw [show (thetaG F) ^ (Fintype.card F ^ (n + (k + 1)))
          - (thetaG F) ^ (Fintype.card F ^ n)
        = -((thetaG F) ^ (Fintype.card F ^ n)
          - (thetaG F) ^ (Fintype.card F ^ (k + 1 + n))) by
        rw [show k + 1 + n = n + (k + 1) by omega]
        ring]
      rw [show (-1 : LaurentSeries F) ^ (k + 1) = (-1) ^ k * (-1) by rw [pow_succ]]
      ring

/-- 前序因子均非零，因为 `θ^{q^j}` 的指数两两不同。 -/
theorem polePrefix_ne_zero (n : ℕ) : polePrefix F n ≠ 0 := by
  unfold polePrefix
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hjn : j + 1 ≠ n := by
    simp only [Finset.mem_range] at hj
    omega
  exact sub_ne_zero.mpr fun h => by
    have hv := congrArg Valued.v h
    rw [v_thetaG_pow, v_thetaG_pow, WithZero.exp_inj] at hv
    have hq : Fintype.card F ^ (j + 1) = Fintype.card F ^ n := by exact_mod_cast hv
    exact hjn (Nat.pow_right_injective (two_le_card F) hq)

/-- 第 n 个极点、第 k 个尾部指标的留数代数核。 -/
noncomputable def poleResidueTerm (n k : ℕ) (β : LaurentSeries F) : LaurentSeries F :=
  (-1 : LaurentSeries F) ^ n *
    (β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹) ^ (Fintype.card F ^ n) *
    (polePrefix F n)⁻¹

/-- **一般极点有限项公式**：原插值项剔除奇异因子并令 `t=θ^{q^n}` 后，
等于 `poleResidueTerm n k`。 -/
theorem residue_term_at_pole_eq (hcard : Fintype.card F = p ^ f)
    (n k : ℕ) (β : LaurentSeries F) :
    (-1 : LaurentSeries F) ^ (n + k) * β ^ (Fintype.card F ^ (n + k)) *
        ((polePrefix F n) * poleTail F n k)⁻¹
      = poleResidueTerm F n k β := by
  rw [poleTail_eq F p f hcard, mul_inv, mul_inv]
  have hβpow : β ^ (Fintype.card F ^ (n + k)) =
      (β ^ (Fintype.card F ^ k)) ^ (Fintype.card F ^ n) := by
    rw [← pow_mul]
    congr 1
    rw [pow_add, mul_comm]
  rw [hβpow]
  have hsq : (-1 : LaurentSeries F) ^ k * (-1) ^ k = 1 := by
    rw [← pow_add, show k + k = 2 * k by ring, pow_mul]
    norm_num
  have hsign : (-1 : LaurentSeries F) ^ (n + k) * ((-1) ^ k)⁻¹ = (-1) ^ n := by
    rw [inv_neg_one_pow, pow_add, mul_assoc, hsq, mul_one]
  rw [poleResidueTerm, mul_pow]
  rw [show (-1 : LaurentSeries F) ^ (n + k) *
      (β ^ (Fintype.card F ^ k)) ^ (Fintype.card F ^ n) *
      ((polePrefix F n)⁻¹ * (((-1) ^ k)⁻¹ *
        (carlitzLGen F k ^ (Fintype.card F ^ n))⁻¹))
      = ((-1 : LaurentSeries F) ^ (n + k) * ((-1) ^ k)⁻¹) *
        ((β ^ (Fintype.card F ^ k)) ^ (Fintype.card F ^ n) *
          (carlitzLGen F k ^ (Fintype.card F ^ n))⁻¹ *
          (polePrefix F n)⁻¹) by ring, hsign]
  ring

/-- 一般极点的留数级数。 -/
noncomputable def poleResidueSeries (n : ℕ) (β : LaurentSeries F) (k : ℕ) : LaurentSeries F :=
  (β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹) ^ (Fintype.card F ^ n)

/-- 原对数项可和时，各 q^n 次幂的留数项可和。 -/
theorem summable_poleResidueSeries (hcard : Fintype.card F = p ^ f)
    (n : ℕ) {β : LaurentSeries F} {m : ℤ}
    (hm : Valued.v β = WithZero.exp m) (hm1 : m ≤ 1) :
    Summable (poleResidueSeries F n β) := by
  have hsum := summable_pow_prime_pow (F := F) (p := p)
    (g := fun k => β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹)
    (summable_logCarlitzEval F hm hm1) (f * n)
  have hq : Fintype.card F ^ n = p ^ (f * n) := by
    rw [hcard, pow_mul]
  unfold poleResidueSeries
  simp_rw [hq]
  exact hsum

/-- **一般极点留数总和**：`Σ_k Res_{n,k}=(-1)^n/P_n*(log_Cβ)^{q^n}`。 -/
theorem tsum_poleResidueSeries_eq (hcard : Fintype.card F = p ^ f)
    (n : ℕ) {β : LaurentSeries F} {m : ℤ}
    (hm : Valued.v β = WithZero.exp m) (hm1 : m ≤ 1) :
    (∑' k, poleResidueSeries F n β k) =
      (logCarlitzEval F β) ^ (Fintype.card F ^ n) := by
  have htsum := tsum_pow_prime_pow (F := F) (p := p)
    (g := fun k => β ^ (Fintype.card F ^ k) * (carlitzLGen F k)⁻¹)
    (summable_logCarlitzEval F hm hm1) (f * n)
  have hq : Fintype.card F ^ n = p ^ (f * n) := by
    rw [hcard, pow_mul]
  unfold poleResidueSeries
  simp_rw [hq]
  exact htsum.symm

/-- 乘以固定前缀与符号后的完整留数和。 -/
theorem tsum_poleResidueTerm_eq (hcard : Fintype.card F = p ^ f)
    (n : ℕ) {β : LaurentSeries F} {m : ℤ}
    (hm : Valued.v β = WithZero.exp m) (hm1 : m ≤ 1) :
    (∑' k, poleResidueTerm F n k β) =
      (-1 : LaurentSeries F) ^ n * (polePrefix F n)⁻¹ *
        (logCarlitzEval F β) ^ (Fintype.card F ^ n) := by
  have hpoint : (fun k => poleResidueTerm F n k β) =
      fun k => ((-1 : LaurentSeries F) ^ n * (polePrefix F n)⁻¹) *
        poleResidueSeries F n β k := by
    funext k
    simp only [poleResidueTerm, poleResidueSeries]
    ring
  rw [hpoint, tsum_mul_left, tsum_poleResidueSeries_eq F p f hcard n hm hm1]

/-- `log_C β ≠ 0` 时，每个一般极点的完整留数和非零。 -/
theorem tsum_poleResidueTerm_ne_zero (hcard : Fintype.card F = p ^ f)
    (n : ℕ) {β : LaurentSeries F} {m : ℤ}
    (hm : Valued.v β = WithZero.exp m) (hm1 : m ≤ 1)
    (hlog : logCarlitzEval F β ≠ 0) :
    (∑' k, poleResidueTerm F n k β) ≠ 0 := by
  rw [tsum_poleResidueTerm_eq F p f hcard n hm hm1]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (inv_ne_zero (polePrefix_ne_zero F n))) (pow_ne_zero _ hlog)

/-- `u_G` 在所有一般极点处的留数和非零。 -/
theorem tsum_poleResidueTerm_uG_ne_zero (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (n : ℕ) :
    (∑' k, poleResidueTerm F n k (uG F)) ≠ 0 := by
  apply tsum_poleResidueTerm_ne_zero F p f hcard n
    (m := -1) (v_uG_eq F) (by norm_num)
  exact lamG₁_ne_zero F p f hf hcard

/-- `w_G` 在所有一般极点处的留数和非零。 -/
theorem tsum_poleResidueTerm_wG_ne_zero (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (n : ℕ) :
    (∑' k, poleResidueTerm F n k (wG (F := F))) ≠ 0 := by
  apply tsum_poleResidueTerm_ne_zero F p f hcard n
    (m := -1) (v_wG_eq F) (by norm_num)
  exact lamG₂_ne_zero F p f hf hcard

end OmegaGen
end Positive
end FormalDerivativeSchanuel
