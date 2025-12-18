import FormalDerivativeSchanuel.Positive.CarlitzComposeFormal
import FormalDerivativeSchanuel.Positive.CarlitzTsumFiber

/-!
# Carlitz 指数幂的系数与复合系数（解析求值的代数准备）

* `coeff_expCarlitzSeriesG_pow_pow_eq`：`E^{q^j}` 在 `q^{i+j}` 处的系数为 `(D_i⁻¹)^{q^j}`；
* `coeff_expCarlitzSeriesG_pow_pow_eq_zero`：其余 `q` 幂指数处系数为零；
* `coeff_subst_exp_log_pow`：`L.subst E` 在 `q^n` 处的系数是
  `Σ_{j=0}^n L_j⁻¹·(D_{n−j}⁻¹)^{q^j}`；
* 与形式复合恒等式 `L.subst E = X` 合起来，这给出该系数为 `1`（`n = 0`）
  或 `0`（`n ≥ 1`）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open Filter
open scoped Topology WithZeroTopology

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hf : 1 ≤ f)

/-- `PowerSeries (LaurentSeries F)` 的示性数。 -/
local instance charP_powerSeries' : CharP (PowerSeries (LaurentSeries F)) p :=
  charP_of_injective_ringHom PowerSeries.C_injective p

/-- **`E^{q^j}` 在 `q^{i+j}` 处的系数**：`(D_i⁻¹)^{q^j}`。 -/
theorem coeff_expCarlitzSeriesG_pow_pow_eq (j i : ℕ) :
    PowerSeries.coeff ((p ^ f) ^ (i + j))
        ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j))
      = ((CarlitzGen.carlitzDGen (p ^ f) (thetaG F) i)⁻¹) ^ ((p ^ f) ^ j) := by
  induction j generalizing i with
  | zero =>
      simpa using coeff_expCarlitzSeriesG_pow F p f hf i
  | succ j ih =>
      have hmain : (expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ (j + 1))
          = PowerSeries.map (iterateFrobenius (LaurentSeries F) p f)
              (PowerSeries.expand (p ^ f) (pow_ne_zero f (Fact.out : Nat.Prime p).ne_zero)
                ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j))) := by
        rw [show (p ^ f) ^ (j + 1) = (p ^ f) ^ j * (p ^ f) by rw [pow_succ]]
        rw [pow_mul]
        exact (PowerSeries.map_iterateFrobenius_expand (R := LaurentSeries F) p
          (Fact.out : Nat.Prime p).ne_zero
          ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j)) f).symm
      have hq0 : 0 < p ^ f := pow_pos (Fact.out : Nat.Prime p).pos f
      have hpow : (p ^ f) ^ (i + (j + 1)) = p ^ f * (p ^ f) ^ (i + j) := by
        rw [show i + (j + 1) = (i + j) + 1 by omega, pow_succ]
        ring
      rw [hmain, hpow, PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
      rw [ih i, iterateFrobenius_def, ← pow_mul]
      congr 1

/-- **`E^{q^j}` 在其余指数处的系数为零**：
若 `m` 不能写成 `q^{i+j}`，则系数为零。 -/
theorem coeff_expCarlitzSeriesG_pow_pow_eq_zero (j m : ℕ)
    (hm : ∀ i, m ≠ (p ^ f) ^ (i + j)) :
    PowerSeries.coeff m ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j)) = 0 := by
  induction j generalizing m with
  | zero =>
      simpa using coeff_expCarlitzSeriesG_not_pow F p f hf hm
  | succ j ih =>
      have hmain : (expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ (j + 1))
          = PowerSeries.map (iterateFrobenius (LaurentSeries F) p f)
              (PowerSeries.expand (p ^ f) (pow_ne_zero f (Fact.out : Nat.Prime p).ne_zero)
                ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j))) := by
        rw [show (p ^ f) ^ (j + 1) = (p ^ f) ^ j * (p ^ f) by rw [pow_succ]]
        rw [pow_mul]
        exact (PowerSeries.map_iterateFrobenius_expand (R := LaurentSeries F) p
          (Fact.out : Nat.Prime p).ne_zero
          ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j)) f).symm
      have hq0 : 0 < p ^ f := pow_pos (Fact.out : Nat.Prime p).pos f
      rw [hmain, PowerSeries.coeff_map]
      by_cases hdvd : p ^ f ∣ m
      · obtain ⟨t, rfl⟩ := hdvd
        rw [PowerSeries.coeff_expand_mul]
        by_cases ht : ∃ i, t = (p ^ f) ^ (i + j)
        · obtain ⟨i, rfl⟩ := ht
          exfalso
          apply hm i
          rw [show i + (j + 1) = (i + j) + 1 by omega, pow_succ]
          ring
        · have ht' : ∀ i, t ≠ (p ^ f) ^ (i + j) := by
            intro i hi
            exact ht ⟨i, hi⟩
          rw [ih t ht', iterateFrobenius_def,
            zero_pow (pow_ne_zero f (Fact.out : Nat.Prime p).ne_zero)]
      · rw [PowerSeries.coeff_expand_of_not_dvd (R := LaurentSeries F) (p ^ f)
          (pow_ne_zero f (Fact.out : Nat.Prime p).ne_zero)
          ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j)) hdvd]
        rw [iterateFrobenius_def,
          zero_pow (pow_ne_zero f (Fact.out : Nat.Prime p).ne_zero)]

/-- **`L.subst E` 在 `q^n` 处的系数**：`Σ_{j=0}^n L_j⁻¹·(D_{n−j}⁻¹)^{q^j}`。 -/
theorem coeff_subst_exp_log_pow (hcard : Fintype.card F = p ^ f) (n : ℕ) :
    PowerSeries.coeff ((p ^ f) ^ n)
      (PowerSeries.subst (expCarlitzSeriesG F p f hf) (logCarlitzSeries F))
      = ∑ j ∈ Finset.range (n + 1),
          (carlitzLGen F j)⁻¹ *
            (((CarlitzGen.carlitzDGen (p ^ f) (thetaG F) (n - j))⁻¹) ^ ((p ^ f) ^ j)) := by
  have hE := hasSubst_expCarlitzSeriesG F p f hf
  have hq2 : 2 ≤ p ^ f := by
    have := CarlitzGen.one_lt_prime_pow (Fact.out : Nat.Prime p) hf
    omega
  have hinj : Function.Injective (fun j : ℕ => (p ^ f) ^ j) :=
    Nat.pow_right_injective hq2
  have hq_eq : p ^ f = Fintype.card F := by rw [hcard]
  rw [PowerSeries.coeff_subst' hE]
  set s : Finset ℕ := (Finset.range (n + 1)).image (fun j => (p ^ f) ^ j) with hs
  have hsupp : Function.support (fun d : ℕ =>
      (PowerSeries.coeff d (logCarlitzSeries F)) •
        (PowerSeries.coeff ((p ^ f) ^ n)
          ((expCarlitzSeriesG F p f hf) ^ d))) ⊆ ↑s := by
    intro d hd
    rw [Finset.mem_coe, hs, Finset.mem_image]
    by_cases hdq : ∃ j, d = (p ^ f) ^ j
    · obtain ⟨j, rfl⟩ := hdq
      refine ⟨j, ?_, rfl⟩
      rw [Finset.mem_range]
      by_contra hjn
      push_neg at hjn
      have hzero : PowerSeries.coeff ((p ^ f) ^ n)
          ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j)) = 0 := by
        refine coeff_expCarlitzSeriesG_pow_pow_eq_zero F p f hf j ((p ^ f) ^ n) ?_
        intro i hi
        have hn : n = i + j := hinj hi
        omega
      exfalso
      exact hd (by
        change (PowerSeries.coeff ((p ^ f) ^ j) (logCarlitzSeries F)) •
            (PowerSeries.coeff ((p ^ f) ^ n)
              ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j))) = 0
        rw [hzero, smul_zero])
    · have hzero : PowerSeries.coeff d (logCarlitzSeries F) = 0 := by
        refine coeff_logCarlitzSeries_not_pow F d ?_
        intro k hk
        apply hdq
        refine ⟨k, ?_⟩
        rw [← hq_eq] at hk
        exact hk
      exfalso
      exact hd (by
        change (PowerSeries.coeff d (logCarlitzSeries F)) •
            (PowerSeries.coeff ((p ^ f) ^ n)
              ((expCarlitzSeriesG F p f hf) ^ d)) = 0
        rw [hzero, zero_smul])
  rw [finsum_eq_sum_of_support_subset (fun d : ℕ =>
      (PowerSeries.coeff d (logCarlitzSeries F)) •
        (PowerSeries.coeff ((p ^ f) ^ n)
          ((expCarlitzSeriesG F p f hf) ^ d))) hsupp]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hqj : (p ^ f) ^ j = (Fintype.card F) ^ j := by rw [hq_eq]
    have hlog : PowerSeries.coeff ((p ^ f) ^ j) (logCarlitzSeries F)
        = (carlitzLGen F j)⁻¹ := by
      rw [hqj, coeff_logCarlitzSeries_pow]
    have hdn : (p ^ f) ^ n = (p ^ f) ^ ((n - j) + j) := by
      rw [Nat.sub_add_cancel (by omega : j ≤ n)]
    have hcoeff : PowerSeries.coeff ((p ^ f) ^ n)
        ((expCarlitzSeriesG F p f hf) ^ ((p ^ f) ^ j))
        = ((CarlitzGen.carlitzDGen (p ^ f) (thetaG F) (n - j))⁻¹) ^ ((p ^ f) ^ j) := by
      rw [hdn]
      exact coeff_expCarlitzSeriesG_pow_pow_eq F p f hf j (n - j)
    rw [hlog, hcoeff, smul_eq_mul]
  · intro x _ y _ hxy
    exact hinj hxy

/-- **复合系数恒等式**：`L.subst E = X` 给出的 `h_n = δ_{n,0}`。 -/
theorem sum_range_coeff_exp_log (hf : 1 ≤ f) (hcard : Fintype.card F = p ^ f) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
        (carlitzLGen F j)⁻¹ *
          (((CarlitzGen.carlitzDGen (p ^ f) (thetaG F) (n - j))⁻¹) ^ ((p ^ f) ^ j)))
      = if n = 0 then 1 else 0 := by
  rw [← coeff_subst_exp_log_pow F p f hf hcard n,
    subst_exp_log_eq_X F p f hf hcard, PowerSeries.coeff_X]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hq2 : 2 ≤ p ^ f := by
      have := CarlitzGen.one_lt_prime_pow (Fact.out : Nat.Prime p) hf
      omega
    have hinj : Function.Injective (fun j : ℕ => (p ^ f) ^ j) :=
      Nat.pow_right_injective hq2
    have hne : (p ^ f) ^ n ≠ 1 := by
      intro h
      have h' : (p ^ f) ^ n = (p ^ f) ^ 0 := by simpa using h
      exact hn (hinj h')
    rw [if_neg hne, if_neg hn]

end OmegaGen
end Positive
end FormalDerivativeSchanuel
