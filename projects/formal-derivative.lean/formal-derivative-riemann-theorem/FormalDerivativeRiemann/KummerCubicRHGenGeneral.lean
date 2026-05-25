import FormalDerivativeRiemann.KummerCubicRHGenBQ
import FormalDerivativeRiemann.KummerCubicRHGeneralQ
import FormalDerivativeRiemann.KummerTowerGen
import FormalDerivativeRiemann.KummerPowerSumBound

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意次数 Kummer L 的 RH（任意基域，经 6 次扩域塔，逻辑块 S34）

把 S10 的 `LpolyGenR_root_normSq_quartic_general` 从 `deg D = 4` 推广到
任意 `deg D = d`（`3 ∤ d`、`2 ≤ d ≤ p`）：

任意有限域 `F`、首一平方自由 `D`（`deg D = d`）、非平凡三次特征 `φ`：
`L_φ` 的每个零点 `‖u‖² = q⁻¹`。

证明（塔下降）：写 `q = p^e`，取 `K = F_{q^6}`（`#K = p^{6e}`）。
`BQ_tower_eq_gen_kummer`：`BQ^{(K)}_m = BQ^{(F)}_{6m}`；
S32 的 `BQ_le_sqrt_gen` 在 `K` 上给
`‖BQ^{(K)}_m‖ ≤ (2dp+p+1)(√q)^{6m} + d`。
对 `β_i = α_i^6` 用 `norm_le_sqrt_of_powerSum_bound` 得
`‖α_i‖^6 ≤ (√q)^6`，故 `‖α_i‖ ≤ √q`；最后走 S17 的条件 RH 装配
（首项系数由 S16 无条件给出）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **任意次数 Kummer L 的 RH（任意基域）**：零点 `‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_cubic_squarefree_general {D : F[X]} {d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hdp : d ≤ p) (hp1 : p % 3 = 1) (hsf : Squarefree D)
    {φ : Xm F 3} (hφ1 : φ.1 ≠ 1)
    {u : ℂ} (hu : (LpolyGenR φ D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  have hDpos : 0 < D.natDegree := by
    rw [hdeg]
    omega
  have hr : 1 ≤ d := by omega
  -- 消失性 `A_n = 0 (n ≥ d)`
  have hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0 := by
    intro n hn
    have hlt : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
    by_cases h1 : d % 3 = 1
    · exact AQ_eq_zero_of_monic_of_mod hφ1 hφ3 hD hdeg hr h1 hn
    · have h2 : d % 3 = 2 := by omega
      exact AQ_eq_zero_of_monic_of_mod_sq hφ1 hφ3 hD hdeg hr h2 hn
  -- `q = p^e`
  obtain ⟨e, hpp, hcardF⟩ := FiniteField.card F p
  have hcardF' : Fintype.card F = p ^ (e : ℕ) := hcardF
  have he1 : 1 ≤ (e : ℕ) := Nat.succ_le_of_lt e.pos
  -- 6 次扩域 `K`
  let K := FiniteField.Extension F p 6
  haveI : NeZero (6 : ℕ) := ⟨by norm_num⟩
  have hcardK : Fintype.card K = Fintype.card F ^ 6 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p 6,
      ← Nat.card_eq_fintype_card]
  have hcardK6 : Fintype.card K = p ^ (6 * (e : ℕ)) := by
    rw [hcardK, hcardF', ← pow_mul]
    congr 1
    ring
  -- 扩域上的 `BQ` 界
  have hDK : (D.map (algebraMap F K)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hdeg]
  have hφK3 : (kummerNormCharUnit (k := F) (K := K) φ.1) ^ 3 = 1 :=
    kummerNormCharUnit_pow_three φ.1 hφ3
  have hφK1 : (kummerNormCharUnit (k := F) (K := K) φ.1) ≠ 1 :=
    kummerNormCharUnit_ne_one φ.1 hφ1
  have hBQK : ∀ m : ℕ, 1 ≤ m →
      ‖BQ (kummerRes (kummerNormCharUnit (k := F) (K := K) φ.1)
          (D.map (algebraMap F K))) m‖
        ≤ (2 * d * p + p + 1) * Real.sqrt (Fintype.card F) ^ (6 * m) + d := by
    intro m hm
    have h1 := BQ_le_sqrt_gen (F := K) (D := D.map (algebraMap F K)) p (e : ℕ)
      hDK hdmod hd2 hdp hp1 he1 hcardK6 hφK3 hφK1 m hm
    calc ‖BQ (kummerRes (kummerNormCharUnit (k := F) (K := K) φ.1)
          (D.map (algebraMap F K))) m‖
        ≤ (2 * d * p + p + 1) * Real.sqrt (Fintype.card K : ℝ) ^ m + d := h1
      _ = (2 * d * p + p + 1) * Real.sqrt (Fintype.card F) ^ (6 * m) + d := by
          rw [hcardK, Nat.cast_pow,
            sqrt_pow_card (Fintype.card F : ℝ) (by positivity) 6, ← pow_mul]
  -- `√(q^6)^m = (√q)^{6m}`
  have hsqrt6 : ∀ m : ℕ,
      Real.sqrt ((Fintype.card F : ℝ) ^ 6) ^ m
        = Real.sqrt (Fintype.card F) ^ (6 * m) := by
    intro m
    rw [sqrt_pow_card (Fintype.card F : ℝ) (by positivity) 6, ← pow_mul]
  -- 幂和界（`β_i = α_i^6`）
  have hlen : (RpolyK φ D d).roots.toList.length = d - 1 := by
    rw [Multiset.length_toList, card_roots_RpolyK φ D hr]
  haveI : Nonempty (Fin (RpolyK φ D d).roots.toList.length) :=
    ⟨⟨0, by rw [hlen]; omega⟩⟩
  have hS : ∀ m : ℕ, 1 ≤ m →
      ‖∑ i : Fin (RpolyK φ D d).roots.toList.length,
          ((alphaFamK φ D d i) ^ 6) ^ m‖
        ≤ ((2 * d * p + p + 1 + d : ℕ) : ℝ) * Real.sqrt ((Fintype.card F : ℝ) ^ 6) ^ m := by
    intro m hm
    haveI : NeZero m := ⟨by omega⟩
    have hpow : ∀ i : Fin (RpolyK φ D d).roots.toList.length,
        ((alphaFamK φ D d i) ^ 6) ^ m = (alphaFamK φ D d i) ^ (6 * m) := by
      intro i
      rw [← pow_mul]
    simp only [hpow]
    have hsum : (∑ i : Fin (RpolyK φ D d).roots.toList.length,
        (alphaFamK φ D d i) ^ (6 * m)) = -BQ (kummerRes φ.1 D) (6 * m) := by
      have h1 := sum_pow_alphaFamK φ D (r := d) (j := 6 * m - 1)
      have h2 := sum_pow_roots_K φ D hDpos (r := d) hr hvan (6 * m - 1)
      have hj : 6 * m - 1 + 1 = 6 * m := by omega
      rw [hj] at h1 h2
      rw [h1, h2]
    rw [hsum, norm_neg]
    have htower := BQ_tower_eq_gen_kummer (k := F) (K := K) (p := p) (N := 6)
      (D := D) hcardK φ.1 m
    rw [← htower]
    have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) ^ (6 * m) := by
      calc (1 : ℝ) = 1 ^ (6 * m) := (one_pow _).symm
        _ ≤ Real.sqrt (Fintype.card F) ^ (6 * m) := by
            apply pow_le_pow_left₀
            · norm_num
            · rw [Real.one_le_sqrt]
              exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
    have hd1 : (d : ℝ) ≤ d * Real.sqrt (Fintype.card F) ^ (6 * m) := by
      have hd0 : (0 : ℝ) ≤ d := by positivity
      nlinarith
    push_cast
    calc ‖BQ (kummerRes (kummerNormCharUnit (k := F) (K := K) φ.1)
          (D.map (algebraMap F K))) m‖
        ≤ (2 * (d : ℝ) * p + p + 1) * Real.sqrt (Fintype.card F) ^ (6 * m) + d := hBQK m hm
      _ ≤ (2 * (d : ℝ) * p + p + 1) * Real.sqrt (Fintype.card F) ^ (6 * m)
            + d * Real.sqrt (Fintype.card F) ^ (6 * m) := by linarith
      _ = (2 * (d : ℝ) * p + p + 1 + d) * Real.sqrt (Fintype.card F) ^ (6 * m) := by ring
      _ = (2 * (d : ℝ) * p + p + 1 + d) * Real.sqrt ((Fintype.card F : ℝ) ^ 6) ^ m := by
          rw [hsqrt6 m]
  -- 逐根上界
  have hup : ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card F) := by
    intro i
    have h := norm_le_sqrt_of_powerSum_bound
      (α := fun i => (alphaFamK φ D d i) ^ 6)
      (C := ((2 * d * p + p + 1 + d : ℕ) : ℝ)) (Q := ((Fintype.card F : ℝ) ^ 6))
      (by positivity) (by positivity) hS i
    rw [norm_pow] at h
    rw [sqrt_pow_card (Fintype.card F : ℝ) (by positivity) 6] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _)
      (by norm_num : (6 : ℕ) ≠ 0)).mp h
  exact LpolyGenR_root_normSq_cubic_squarefree_RH p hD hdeg hd2 hdmod hsf hφ1 hup hu

/-- **任意次数 Kummer L 的临界线（任意基域）**：`u = q^{-s}` 零点 ⇒ `Re s = 1/2`。 -/
theorem LpolyGenR_critical_line_cubic_squarefree_general {D : F[X]} {d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hdp : d ≤ p) (hp1 : p % 3 = 1) (hsf : Squarefree D)
    {φ : Xm F 3} (hφ1 : φ.1 ≠ 1)
    {u s : ℂ} (hu : (LpolyGenR φ D d).eval u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (LpolyGenR_root_normSq_cubic_squarefree_general p hD hdeg hd2 hdmod hdp hp1
      hsf hφ1 hu) hs

end Kummer
end FormalDerivativeRiemann
