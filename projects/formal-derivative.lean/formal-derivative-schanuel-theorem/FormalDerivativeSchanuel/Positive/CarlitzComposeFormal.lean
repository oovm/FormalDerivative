import FormalDerivativeSchanuel.Positive.CarlitzDerivative
import FormalDerivativeSchanuel.Positive.CarlitzEvalGenFuncEq
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Carlitz 指数与对数的形式复合逆（25 号 · 下一层·复合逆的形式层）

本块在幂级数层证明：一般素数幂 `q = p^f` 的 Carlitz 指数

`E(X) = Σ_i X^{q^i}/D_i`

与 Carlitz 对数

`L(X) = Σ_k X^{q^k}/L_k`

满足两条函数方程：

* `E(θX) = θ·E(X) + E(X)^q`（指数函数方程）；
* `L(θY + Y^q) = θ·L(Y)`（对数函数方程）。

由此得到 `H = L.subst E` 的缩放关系 `H(θX) = θ·H(X)`，再由系数比较
`(θ^n − θ)·h_n = 0` 与 `θ^n ≠ θ`（`n ≥ 2`）证明 `H = X`。
反向复合由 `subst_eq_X_of_subst_eq_X` 自动得到。

这是「闭球双侧互逆」的形式层；解析求值在后续块。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]

/-- 一般素数幂 `q = p^f` 的 Carlitz 指数幂级数 `E(X) = Σ_i X^{q^i}/D_i`。 -/
noncomputable def expCarlitzSeriesG (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hf : 1 ≤ f) : PowerSeries (LaurentSeries F) :=
  CarlitzGen.expCarlitzGen (p ^ f) (CarlitzGen.one_lt_prime_pow (Fact.out : Nat.Prime p) hf)
    (thetaG F)

section FormalCoeff

variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hf : 1 ≤ f)

/-- `E` 在 `q^k` 次项的系数为 `D_k⁻¹`。 -/
theorem coeff_expCarlitzSeriesG_pow (k : ℕ) :
    PowerSeries.coeff ((p ^ f) ^ k) (expCarlitzSeriesG F p f hf)
      = (CarlitzGen.carlitzDGen (p ^ f) (thetaG F) k)⁻¹ :=
  CarlitzGen.coeff_expCarlitzGen_pow (p ^ f) _ (thetaG F) k

/-- 非 `q` 的幂次项系数为零。 -/
theorem coeff_expCarlitzSeriesG_not_pow {n : ℕ} (hn : ∀ i, n ≠ (p ^ f) ^ i) :
    PowerSeries.coeff n (expCarlitzSeriesG F p f hf) = 0 :=
  CarlitzGen.coeff_expCarlitzGen_not_pow (p ^ f) _ (thetaG F) n hn

/-- `E` 的常数项为零。 -/
theorem constantCoeff_expCarlitzSeriesG :
    PowerSeries.constantCoeff (expCarlitzSeriesG F p f hf) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_expCarlitzSeriesG_not_pow F p f hf (fun i => by
    have hp1 : 1 < p ^ f := CarlitzGen.one_lt_prime_pow (Fact.out : Nat.Prime p) hf
    have hq : 0 < (p ^ f) ^ i := pow_pos (by omega) i
    omega)

/-- `E` 可代入（常数项为零）。 -/
theorem hasSubst_expCarlitzSeriesG :
    PowerSeries.HasSubst (expCarlitzSeriesG F p f hf) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_expCarlitzSeriesG F p f hf)

/-- **指数函数方程（幂级数层）**：`E(θX) = θ·E(X) + E(X)^q`。 -/
theorem rescale_theta_expCarlitzSeriesG (hcard : Fintype.card F = p ^ f) :
    PowerSeries.rescale (thetaG F) (expCarlitzSeriesG F p f hf)
      = PowerSeries.C (thetaG F) * expCarlitzSeriesG F p f hf
        + (expCarlitzSeriesG F p f hf) ^ (p ^ f) := by
  have hrec : ∀ k : ℕ,
      (CarlitzGen.carlitzDGen (p ^ f) (thetaG F) (k + 1))⁻¹ * (thetaG F) ^ ((p ^ f) ^ (k + 1))
        = thetaG F * (CarlitzGen.carlitzDGen (p ^ f) (thetaG F) (k + 1))⁻¹
          + ((CarlitzGen.carlitzDGen (p ^ f) (thetaG F) k)⁻¹) ^ (p ^ f) := by
    intro k
    rw [← hcard]
    exact inv_carlitzDGen_succ_mul_theta_pow F k
  apply PowerSeries.ext
  intro n
  unfold expCarlitzSeriesG
  rw [PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_C_mul,
    CarlitzGen.coeff_expCarlitzGen_pow_prime_pow (K := LaurentSeries F) (p := p) (f := f)
      (Fact.out : Nat.Prime p) hf (thetaG F) n]
  by_cases h : ∃ k, n = (p ^ f) ^ k
  · obtain ⟨k, rfl⟩ := h
    rcases k with _ | k
    · -- n = 1
      rw [pow_zero, pow_one, CarlitzGen.coeff_expCarlitzGen_one]
      have hnd : ¬ p ^ f ∣ 1 := by
        intro hd
        have h1 : 2 ≤ p ^ f := by
          have := CarlitzGen.one_lt_prime_pow (Fact.out : Nat.Prime p) hf
          omega
        have h2 := Nat.le_of_dvd (by omega : 0 < 1) hd
        omega
      rw [dif_neg hnd]
      ring
    · -- n = q^(k+1)
      have hq1 : 1 < p ^ f := CarlitzGen.one_lt_prime_pow (Fact.out : Nat.Prime p) hf
      have hq0 : 0 < p ^ f := by omega
      have hdiv : p ^ f ∣ (p ^ f) ^ (k + 1) := by
        exact dvd_trans (dvd_refl _) (dvd_pow_self _ (by omega))
      have hdiv' : (p ^ f) ^ (k + 1) / (p ^ f) = (p ^ f) ^ k := by
        rw [pow_succ]
        exact Nat.mul_div_cancel _ hq0
      rw [dif_pos hdiv, hdiv', iterateFrobenius_def,
        CarlitzGen.coeff_expCarlitzGen_pow (p ^ f) hq1 (thetaG F) k,
        CarlitzGen.coeff_expCarlitzGen_pow (p ^ f) hq1 (thetaG F) (k + 1)]
      rw [mul_comm, hrec k]
  · push_neg at h
    have hnE : PowerSeries.coeff n (expCarlitzSeriesG F p f hf) = 0 :=
      coeff_expCarlitzSeriesG_not_pow F p f hf h
    unfold expCarlitzSeriesG at hnE
    rw [hnE, mul_zero, mul_zero, zero_add]
    by_cases hdvd : p ^ f ∣ n
    · rw [dif_pos hdvd]
      have hnf : ∀ i, n / (p ^ f) ≠ (p ^ f) ^ i := by
        intro i hi
        apply h (i + 1)
        have hmul : p ^ f * (n / (p ^ f)) = n := Nat.mul_div_cancel' hdvd
        rw [pow_succ, ← hmul, hi, mul_comm]
      rw [CarlitzGen.coeff_expCarlitzGen_not_pow (p ^ f) _ (thetaG F) (n / (p ^ f)) hnf]
      rw [iterateFrobenius_def,
        zero_pow (pow_ne_zero f (Fact.out : Nat.Prime p).ne_zero)]
    · rw [dif_neg hdvd]

end FormalCoeff

section FormalLogComp

variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hf : 1 ≤ f)

/-- `PowerSeries (LaurentSeries F)` 的示性数。 -/
local instance charP_powerSeries : CharP (PowerSeries (LaurentSeries F)) p :=
  charP_of_injective_ringHom PowerSeries.C_injective p

/-- `G = θX + X^q` 的 `q^j` 次幂（Frobenius）：
`(θX + X^q)^{q^j} = θ^{q^j}·X^{q^j} + X^{q^{j+1}}`。 -/
theorem pow_G_card_pow (hcard : Fintype.card F = p ^ f) (j : ℕ) :
    (PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ (Fintype.card F))
        ^ (Fintype.card F ^ j)
      = PowerSeries.C ((thetaG F) ^ (Fintype.card F ^ j))
          * PowerSeries.X ^ (Fintype.card F ^ j)
        + PowerSeries.X ^ (Fintype.card F ^ (j + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show Fintype.card F ^ (j + 1) = Fintype.card F ^ j * Fintype.card F by
            rw [pow_succ], pow_mul, ih]
      simp only [hcard]
      rw [add_pow_char_pow]
      congr 1
      · rw [mul_pow, ← map_pow, pow_mul, pow_mul]
      · rw [← pow_mul]
        rw [pow_succ, pow_succ, pow_succ]

/-- `G^{q^j}` 在 `n` 处的系数。 -/
theorem coeff_G_card_pow (hcard : Fintype.card F = p ^ f) (j n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ (Fintype.card F))
          ^ (Fintype.card F ^ j))
      = (if n = Fintype.card F ^ j then (thetaG F) ^ (Fintype.card F ^ j) else 0)
        + (if n = Fintype.card F ^ (j + 1) then 1 else 0) := by
  rw [pow_G_card_pow F p f hcard j, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  by_cases h1 : n = Fintype.card F ^ j <;>
    by_cases h2 : n = Fintype.card F ^ (j + 1) <;> simp [h1, h2]

/-- `G = θX + X^q` 可代入（常数项为零）。 -/
theorem hasSubst_G :
    PowerSeries.HasSubst
      (PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ (Fintype.card F)) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hq : Fintype.card F ≠ 0 := by have := two_le_card F; omega
  have hq1 : Fintype.card F ≠ 1 := by have := two_le_card F; omega
  simp [hq1, Ne.symm hq]

/-- `X` 整除 `G = θX + X^q`。 -/
theorem X_dvd_G :
    PowerSeries.X ∣
      (PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ (Fintype.card F)) := by
  have hq1 : 1 ≤ Fintype.card F := by have := two_le_card F; omega
  refine ⟨PowerSeries.C (thetaG F) + PowerSeries.X ^ (Fintype.card F - 1), ?_⟩
  rw [mul_add, mul_comm PowerSeries.X (PowerSeries.C (thetaG F)),
    ← pow_succ', Nat.sub_add_cancel hq1]

/-- **代入系数公式**：`L.subst G` 在 `n` 处的系数化为 `range (n+1)` 上的有限和。 -/
theorem coeff_subst_G_eq_sum (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.subst
          (PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ (Fintype.card F))
          (logCarlitzSeries F))
      = ∑ d ∈ Finset.range (n + 1),
          (PowerSeries.coeff d (logCarlitzSeries F)) •
            (PowerSeries.coeff n
              ((PowerSeries.C (thetaG F) * PowerSeries.X
                + PowerSeries.X ^ (Fintype.card F)) ^ d)) := by
  have hG := hasSubst_G F
  rw [PowerSeries.coeff_subst' hG]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro d hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hdn
  push_neg at hdn
  have hXdvd : PowerSeries.X ^ d ∣
      (PowerSeries.C (thetaG F) * PowerSeries.X
        + PowerSeries.X ^ (Fintype.card F)) ^ d :=
    pow_dvd_pow_of_dvd (X_dvd_G F) d
  have hzero : PowerSeries.coeff n
      ((PowerSeries.C (thetaG F) * PowerSeries.X
        + PowerSeries.X ^ (Fintype.card F)) ^ d) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp hXdvd) n hdn
  exact hd (by
    change (PowerSeries.coeff d (logCarlitzSeries F)) •
        (PowerSeries.coeff n
          ((PowerSeries.C (thetaG F) * PowerSeries.X
            + PowerSeries.X ^ (Fintype.card F)) ^ d)) = 0
    rw [hzero, smul_zero])
/-- `n = 1` 时的有限和：`L(θX + X^q)` 的一次项系数为 `θ`。 -/
theorem sum_range_one :
    ∑ d ∈ Finset.range (1 + 1),
        (PowerSeries.coeff d (logCarlitzSeries F)) •
          (PowerSeries.coeff 1
            ((PowerSeries.C (thetaG F) * PowerSeries.X
              + PowerSeries.X ^ (Fintype.card F)) ^ d))
      = thetaG F * PowerSeries.coeff 1 (logCarlitzSeries F) := by
  have hq1 : Fintype.card F ≠ 1 := by have := two_le_card F; omega
  rw [Finset.sum_eq_single 1]
  · rw [pow_one, coeff_logCarlitzSeries_one]
    have hG1 : PowerSeries.coeff 1
        (PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ (Fintype.card F)) = thetaG F := by
      rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      simp [Ne.symm hq1]
    rw [hG1, smul_eq_mul, one_mul, mul_one]
  · intro b hb hb1
    have hb2 : b < 2 := by simpa using hb
    have hb0 : b = 0 := by omega
    subst hb0
    rw [coeff_logCarlitzSeries_zero, zero_smul]
  · intro hnot
    exact absurd (by simp : (1 : ℕ) ∈ Finset.range (1 + 1)) hnot

/-- `n = q^(k+1)` 时的有限和：两个相邻 `q` 幂项贡献 `θ·b_{k+1}`。 -/
theorem sum_range_pow_succ (hcard : Fintype.card F = p ^ f) (k : ℕ) :
    ∑ d ∈ Finset.range (Fintype.card F ^ (k + 1) + 1),
        (PowerSeries.coeff d (logCarlitzSeries F)) •
          (PowerSeries.coeff (Fintype.card F ^ (k + 1))
            ((PowerSeries.C (thetaG F) * PowerSeries.X
              + PowerSeries.X ^ (Fintype.card F)) ^ d))
      = thetaG F * PowerSeries.coeff (Fintype.card F ^ (k + 1)) (logCarlitzSeries F) := by
  have hq2 : 2 ≤ Fintype.card F := two_le_card F
  have hq0 : 0 < Fintype.card F := by omega
  set a1 : ℕ := Fintype.card F ^ (k + 1) with ha1
  set a2 : ℕ := Fintype.card F ^ k with ha2
  have ha12 : a1 ≠ a2 := by
    intro h
    have := Nat.pow_right_injective hq2 h
    omega
  have hsub : ({a1, a2} : Finset ℕ) ⊆ Finset.range (a1 + 1) := by
    intro d hd
    rw [Finset.mem_range]
    rw [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · omega
    · have h : Fintype.card F ^ k ≤ Fintype.card F ^ (k + 1) :=
        Nat.pow_le_pow_right hq0 (by omega)
      rw [ha2, ha1]
      omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [Finset.sum_pair ha12]
    have hfa1 : (PowerSeries.coeff a1 (logCarlitzSeries F)) •
        (PowerSeries.coeff a1
          ((PowerSeries.C (thetaG F) * PowerSeries.X
            + PowerSeries.X ^ (Fintype.card F)) ^ a1))
        = ((carlitzLGen F (k + 1))⁻¹) * (thetaG F) ^ a1 := by
      rw [ha1, coeff_logCarlitzSeries_pow]
      rw [coeff_G_card_pow F p f hcard (k + 1) (Fintype.card F ^ (k + 1))]
      have hne : Fintype.card F ^ (k + 1) ≠ Fintype.card F ^ (k + 1 + 1) := by
        intro h
        have := Nat.pow_right_injective hq2 h
        omega
      simp [hne]
    have hfa2 : (PowerSeries.coeff a2 (logCarlitzSeries F)) •
        (PowerSeries.coeff a1
          ((PowerSeries.C (thetaG F) * PowerSeries.X
            + PowerSeries.X ^ (Fintype.card F)) ^ a2))
        = (carlitzLGen F k)⁻¹ := by
      rw [ha2, show a1 = Fintype.card F ^ (k + 1) from rfl,
        coeff_logCarlitzSeries_pow,
        coeff_G_card_pow F p f hcard k (Fintype.card F ^ (k + 1))]
      have hne1 : Fintype.card F ^ (k + 1) ≠ Fintype.card F ^ k := by
        intro h
        have := Nat.pow_right_injective hq2 h
        omega
      simp [hne1]
    rw [hfa1, hfa2, mul_comm ((carlitzLGen F (k + 1))⁻¹) ((thetaG F) ^ a1), ha1]
    rw [show (carlitzLGen F k)⁻¹ = (carlitzLGen F (k + 1 - 1))⁻¹ from by
      rw [Nat.add_sub_cancel]]
    rw [logFunctionalCoeff F (by omega : 1 ≤ k + 1)]
    rw [coeff_logCarlitzSeries_pow]
  · intro d hd hdnot
    by_cases hdq : ∃ j, d = Fintype.card F ^ j
    · obtain ⟨j, rfl⟩ := hdq
      have hj1 : j ≠ k + 1 := by
        intro hj
        apply hdnot
        rw [Finset.mem_insert, Finset.mem_singleton]
        left
        rw [ha1, hj]
      have hj2 : j ≠ k := by
        intro hj
        apply hdnot
        rw [Finset.mem_insert, Finset.mem_singleton]
        right
        rw [ha2, hj]
      rw [coeff_logCarlitzSeries_pow,
        show a1 = Fintype.card F ^ (k + 1) from rfl,
        coeff_G_card_pow F p f hcard j (Fintype.card F ^ (k + 1))]
      have hne1 : Fintype.card F ^ (k + 1) ≠ Fintype.card F ^ j := by
        intro h
        exact hj1 (Nat.pow_right_injective hq2 h).symm
      have hne2 : Fintype.card F ^ (k + 1) ≠ Fintype.card F ^ (j + 1) := by
        intro h
        have := Nat.pow_right_injective hq2 h
        exact hj2 (by omega)
      simp [hne1, hne2]
    · rw [coeff_logCarlitzSeries_not_pow F d (fun j hj => hdq ⟨j, hj⟩), zero_smul]

/-- `n` 不是 `q` 的幂时的有限和为零。 -/
theorem sum_range_not_pow (hcard : Fintype.card F = p ^ f) {n : ℕ}
    (hn : ∀ k, n ≠ Fintype.card F ^ k) :
    ∑ d ∈ Finset.range (n + 1),
        (PowerSeries.coeff d (logCarlitzSeries F)) •
          (PowerSeries.coeff n
            ((PowerSeries.C (thetaG F) * PowerSeries.X
              + PowerSeries.X ^ (Fintype.card F)) ^ d))
      = thetaG F * PowerSeries.coeff n (logCarlitzSeries F) := by
  have hq2 : 2 ≤ Fintype.card F := two_le_card F
  rw [Finset.sum_eq_zero]
  · rw [coeff_logCarlitzSeries_not_pow F n hn, mul_zero]
  · intro d _hd
    by_cases hdq : ∃ j, d = Fintype.card F ^ j
    · obtain ⟨j, rfl⟩ := hdq
      rw [coeff_logCarlitzSeries_pow,
        coeff_G_card_pow F p f hcard j n]
      have hne1 : n ≠ Fintype.card F ^ j := by
        intro h
        exact hn j h
      have hne2 : n ≠ Fintype.card F ^ (j + 1) := by
        intro h
        exact hn (j + 1) h
      simp [hne1, hne2]
    · rw [coeff_logCarlitzSeries_not_pow F d (fun j hj => hdq ⟨j, hj⟩), zero_smul]

/-- **对数函数方程（幂级数层）**：`L(θY + Y^q) = θ·L(Y)`。 -/
theorem subst_theta_add_pow_logCarlitzSeries (hcard : Fintype.card F = p ^ f) :
    PowerSeries.subst
      (PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ (Fintype.card F))
      (logCarlitzSeries F)
      = PowerSeries.C (thetaG F) * logCarlitzSeries F := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C_mul, coeff_subst_G_eq_sum F n]
  by_cases hpow : ∃ k, n = Fintype.card F ^ k
  · obtain ⟨k, rfl⟩ := hpow
    rcases k with _ | k
    · exact sum_range_one F
    · exact sum_range_pow_succ F p f hcard k
  · exact sum_range_not_pow F p f hcard (fun k hk => hpow ⟨k, hk⟩)

/-- `L` 的常数项为零。 -/
theorem constantCoeff_logCarlitzSeries :
    PowerSeries.constantCoeff (logCarlitzSeries F) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_logCarlitzSeries_zero F

/-- **`θ^n ≠ θ`（`n ≥ 2`）**：由 `v(θ^n) = exp n` 与 `v(θ) = exp 1` 直接得到。 -/
theorem thetaG_pow_ne_self {n : ℕ} (hn : 2 ≤ n) :
    (thetaG F) ^ n ≠ thetaG F := by
  intro h
  have hθ : thetaG F ≠ 0 := thetaG_ne_zero F
  have hn1 : 1 ≤ n := by omega
  have h1 : (thetaG F) ^ (n - 1) = 1 := by
    have h' : (thetaG F) ^ (n - 1) * thetaG F = thetaG F := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
      exact h
    have := congrArg (fun x => x * (thetaG F)⁻¹) h'
    simpa [mul_assoc, hθ] using this
  have hv := congrArg Valued.v h1
  rw [v_thetaG_pow, Valuation.map_one] at hv
  have hone : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp (0 : ℤ) := by simp
  rw [hone] at hv
  have hzero : (((n - 1 : ℕ)) : ℤ) = 0 := WithZero.exp_inj.mp hv
  omega

/-- **`H = L.subst E` 的缩放关系**：`H(θX) = θ·H(X)`。 -/
theorem subst_exp_log_rescale_theta (hcard : Fintype.card F = p ^ f) :
    PowerSeries.rescale (thetaG F)
        (PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F))
      = PowerSeries.C (thetaG F)
          * PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F) := by
  have hE : PowerSeries.HasSubst (expCarlitzSeriesG F p f hf) :=
    hasSubst_expCarlitzSeriesG F p f hf
  have hG := hasSubst_G F
  rw [PowerSeries.rescale_eq_subst]
  rw [PowerSeries.subst_comp_subst_apply hE (PowerSeries.HasSubst.smul_X' (thetaG F))
    (logCarlitzSeries F)]
  rw [← PowerSeries.rescale_eq_subst, rescale_theta_expCarlitzSeriesG F p f hf hcard]
  have hsubst : PowerSeries.subst (expCarlitzSeriesG F p f hf)
      (PowerSeries.C (thetaG F) * PowerSeries.X + PowerSeries.X ^ (Fintype.card F))
      = PowerSeries.C (thetaG F) * expCarlitzSeriesG F p f hf
        + (expCarlitzSeriesG F p f hf) ^ (p ^ f) := by
    rw [PowerSeries.subst_add hE, PowerSeries.subst_mul hE, PowerSeries.subst_C,
      PowerSeries.subst_pow hE, PowerSeries.subst_X hE, hcard]
    rfl
  rw [← hsubst]
  rw [← PowerSeries.subst_comp_subst_apply hG hE (logCarlitzSeries F)]
  rw [subst_theta_add_pow_logCarlitzSeries F p f hcard]
  rw [PowerSeries.subst_mul hE, PowerSeries.subst_C]
  rfl

/-- **`E` 的形式导数**：`E'(X) = 1`（`q = p^f` 版本）。 -/
theorem derivative_expCarlitzSeriesG (hcard : Fintype.card F = p ^ f) :
    PowerSeries.derivative (expCarlitzSeriesG F p f hf) = 1 := by
  have hq1 : 1 < p ^ f := CarlitzGen.one_lt_prime_pow (Fact.out : Nat.Prime p) hf
  apply PowerSeries.ext
  intro n
  unfold expCarlitzSeriesG
  rw [PowerSeries.coeff_derivative]
  by_cases h : ∃ k, n + 1 = (p ^ f) ^ k
  · obtain ⟨k, hk⟩ := h
    rw [hk, CarlitzGen.coeff_expCarlitzGen_pow (p ^ f) hq1 (thetaG F) k]
    by_cases hk0 : k = 0
    · subst hk0
      rw [pow_zero] at hk
      have hn : n = 0 := by omega
      subst hn
      rw [CarlitzGen.carlitzDGen_zero, inv_one, Nat.cast_zero, zero_add, one_mul,
        PowerSeries.coeff_one, if_pos rfl]
    · have hzero : ((((p ^ f) ^ k : ℕ)) : LaurentSeries F) = 0 := by
        rw [← hcard]
        exact card_pow_cast_eq_zero F p f hcard hk0
      rw [← Nat.cast_one, ← Nat.cast_add, hk, hzero, mul_zero,
        PowerSeries.coeff_one, if_neg]
      have hq2 : 2 ≤ (p ^ f) ^ k := by
        calc 2 ≤ p ^ f := by have := hq1; omega
          _ ≤ (p ^ f) ^ k := Nat.le_self_pow (by omega : k ≠ 0) _
      omega
  · rw [CarlitzGen.coeff_expCarlitzGen_not_pow (p ^ f) hq1 (thetaG F) (n + 1)
        (fun k hk => h ⟨k, hk⟩), zero_mul, PowerSeries.coeff_one, if_neg]
    intro hn0
    exact h ⟨0, by rw [hn0]; simp⟩

/-- **`H = L.subst E` 的常数项为零**。 -/
theorem constantCoeff_subst_exp_log :
    PowerSeries.constantCoeff
        (PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F)) = 0 := by
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F)) = 0
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (constantCoeff_expCarlitzSeriesG F p f hf), constantCoeff_logCarlitzSeries F,
    map_zero]

/-- **`H` 的一次项系数为 `1`**。 -/
theorem coeff_one_subst_exp_log (hcard : Fintype.card F = p ^ f) :
    PowerSeries.coeff 1
        (PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F)) = 1 := by
  have hE := hasSubst_expCarlitzSeriesG F p f hf
  have hderH : PowerSeries.derivative
      (PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F)) = 1 := by
    rw [PowerSeries.derivative_subst hE,
      derivative_logCarlitzSeries F p f hcard,
      derivative_expCarlitzSeriesG F p f hf hcard]
    rw [show (1 : PowerSeries (LaurentSeries F)) = PowerSeries.C 1 from
      (map_one PowerSeries.C).symm, PowerSeries.subst_C]
    simp
  have := congrArg (fun s => PowerSeries.coeff 0 s) hderH
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_one] at this
  simpa using this

/-- **形式复合逆（一侧）**：`log_C.subst e_C = X`。 -/
theorem subst_exp_log_eq_X (hcard : Fintype.card F = p ^ f) :
    PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F) = PowerSeries.X := by
  have htheta := subst_exp_log_rescale_theta F p f hf hcard
  apply PowerSeries.ext
  intro n
  rcases n with _ | _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_subst_exp_log F p f hf,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  · rw [coeff_one_subst_exp_log F p f hf hcard, PowerSeries.coeff_X]
    simp
  · have hcoef : (thetaG F) ^ (m + 2) *
        PowerSeries.coeff (m + 2)
          (PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F))
        = thetaG F * PowerSeries.coeff (m + 2)
          (PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F)) := by
      have := congrArg (fun s => PowerSeries.coeff (m + 2) s) htheta
      simpa [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul] using this
    have hne : (thetaG F) ^ (m + 2) - thetaG F ≠ 0 :=
      sub_ne_zero.mpr (thetaG_pow_ne_self F (by omega))
    have hzero : ((thetaG F) ^ (m + 2) - thetaG F) *
        PowerSeries.coeff (m + 2)
          (PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F)) = 0 := by
      rw [sub_mul, hcoef, sub_self]
    have hzero' := (mul_eq_zero.mp hzero).resolve_left hne
    rw [hzero', PowerSeries.coeff_X]
    have hmn : m + 2 ≠ 1 := by omega
    simp [hmn]

/-- **形式复合逆（另一侧）**：`e_C.subst log_C = X`。 -/
theorem subst_log_exp_eq_X (hcard : Fintype.card F = p ^ f) :
    PowerSeries.subst (logCarlitzSeries F) (expCarlitzSeriesG F p f hf) = PowerSeries.X := by
  have hL0 : PowerSeries.constantCoeff (logCarlitzSeries F) = 0 :=
    constantCoeff_logCarlitzSeries F
  have hL1 : IsUnit (PowerSeries.coeff 1 (logCarlitzSeries F)) := by
    rw [coeff_logCarlitzSeries_one]
    exact isUnit_one
  exact PowerSeries.subst_eq_X_of_subst_eq_X (logCarlitzSeries F) hL0 hL1
    (hasSubst_expCarlitzSeriesG F p f hf) (subst_exp_log_eq_X F p f hf hcard)

end FormalLogComp

end OmegaGen
end Positive
end FormalDerivativeSchanuel
