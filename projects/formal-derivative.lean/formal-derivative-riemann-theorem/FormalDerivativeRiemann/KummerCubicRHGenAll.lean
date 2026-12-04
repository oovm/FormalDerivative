import FormalDerivativeRiemann.KummerCubicBQBoundGenR
import FormalDerivativeRiemann.KummerCubicRHGen
import FormalDerivativeRiemann.KummerAQVanishingGen
import FormalDerivativeRiemann.KummerCubicBaseChangeGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意次数 Kummer L 的 RH（无 `d ≤ p`、无 `p ≡ 1` 限制，逻辑块 S38）

综合 S35–S37 与 S17：任意有限域 `F`（`q = p^e`、`p ≠ 3`）、任意首一平方自由
`D`（`deg D = d`、`3 ∤ d`、`2 ≤ d`）、非平凡三次特征 `φ`：

`L_φ` 的每个复零点满足 `‖u‖² = q⁻¹`。

证明（塔下降）：取 `r = 2(d+4)`（偶、足够大），`s = e·r`，
`K = F_{q^{2r}}`（`#K = p^{2s}`）。S37 在 `K` 上给
`‖BQ^{(K)}_m‖ ≤ (3dp^r+1)(√#K)^m + d`；`BQ^{(K)}_m = BQ^{(F)}_{2rm}`，
对 `β_i = α_i^{2r}` 用幂和-根界得 `‖α_i‖^{2r} ≤ (√q)^{2r}`，故 `‖α_i‖ ≤ √q`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `r ≥ 1 ⇒ r ≤ 2^r`。 -/
theorem le_two_pow_self : ∀ r : ℕ, r ≤ 2 ^ r
  | 0 => by simp
  | r + 1 => by
      have ih : r ≤ 2 ^ r := le_two_pow_self r
      have hpos : 0 < 2 ^ r := pow_pos (by norm_num) r
      rw [pow_succ]
      nlinarith

/-- **任意次数 Kummer L 的逐根上界（完全无参数限制）**：
`‖alphaFamK φ D d i‖ ≤ √q`。 -/
theorem norm_alphaFamK_le_sqrt_all {D : F[X]} {d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0)
    {φ : Xm F 3} (hφ1 : φ.1 ≠ 1)
    (i : Fin (RpolyK φ D d).roots.toList.length) :
    ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card F) := by
  classical
  have hφ3 : φ.1 ^ 3 = 1 := by simpa [kummerSubgroup] using φ.2
  have hDpos : 0 < D.natDegree := by
    rw [hdeg]
    omega
  have hr1 : 1 ≤ d := by omega
  -- 消失性 `A_n = 0 (n ≥ d)`
  have hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0 := by
    intro n hn
    have hlt : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
    by_cases h1 : d % 3 = 1
    · exact AQ_eq_zero_of_monic_of_mod hφ1 hφ3 hD hdeg hr1 h1 hn
    · have h2 : d % 3 = 2 := by omega
      exact AQ_eq_zero_of_monic_of_mod_sq hφ1 hφ3 hD hdeg hr1 h2 hn
  -- `q = p^e`
  obtain ⟨e, hpp, hcardF⟩ := FiniteField.card F p
  have hcardF' : Fintype.card F = p ^ (e : ℕ) := hcardF
  have he1 : 1 ≤ (e : ℕ) := Nat.succ_le_of_lt e.pos
  -- 参数 `r = 2(d+4)`、`s = e·r`
  set r : ℕ := 2 * (d + 4) with hr_def
  have hr_gt : 2 * d + 2 < r := by
    rw [hr_def]
    omega
  have hr1' : 1 ≤ r := by omega
  have hr2 : 2 ∣ r := ⟨d + 4, by rw [hr_def]⟩
  set s : ℕ := (e : ℕ) * r with hs_def
  have hse : 2 ∣ s := by
    obtain ⟨t, ht⟩ := hr2
    exact ⟨(e : ℕ) * t, by rw [hs_def, ht]; ring⟩
  have hsr : r ≤ s := by
    rw [hs_def]
    calc r = 1 * r := (one_mul r).symm
      _ ≤ (e : ℕ) * r := Nat.mul_le_mul_right r he1
  -- 扩域 `K = F_{q^{2r}}`
  let K := FiniteField.Extension F p (2 * r)
  have h2r0 : 2 * r ≠ 0 := by
    have hpos : 0 < 2 * r := by positivity
    omega
  haveI : NeZero (2 * r) := ⟨h2r0⟩
  have hcardK : Fintype.card K = Fintype.card F ^ (2 * r) := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p (2 * r),
      ← Nat.card_eq_fintype_card]
  have hcardK2s : Fintype.card K = p ^ (2 * s) := by
    rw [hcardK, hcardF', ← pow_mul, hs_def]
    congr 1
    ring
  -- 主上界条件
  have h2dn : 2 * d + 2 ≤ p ^ s := by
    have hps : p ^ s = Fintype.card F ^ r := by
      rw [hs_def, hcardF', pow_mul]
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have h2q : (2 : ℕ) ^ r ≤ Fintype.card F ^ r := Nat.pow_le_pow_left hq2 r
    rw [hps]
    exact le_trans (le_of_lt hr_gt) (le_trans (le_two_pow_self r) h2q)
  have hcoll : d ^ 2 + 2 < p ^ (s - r) * (d * (p ^ r - 1) + 1) := by
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have hpr : (2 : ℕ) ^ r ≤ p ^ r := Nat.pow_le_pow_left hp2 r
    have hrr : r ≤ 2 ^ r := le_two_pow_self r
    have hbig : d ^ 2 + 2 < d * (p ^ r - 1) + 1 := by
      have h1 : 2 * d + 2 ≤ 2 ^ r - 1 := by omega
      have h2 : 2 ^ r - 1 ≤ p ^ r - 1 := by omega
      have h3 : d * (2 * d + 2) + 1 ≤ d * (p ^ r - 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left d (le_trans h1 h2)) 1
      nlinarith
    have hone : 1 ≤ p ^ (s - r) := Nat.one_le_pow _ _ (by omega)
    calc d ^ 2 + 2 < d * (p ^ r - 1) + 1 := hbig
      _ ≤ p ^ (s - r) * (d * (p ^ r - 1) + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
  -- 扩域上的 BQ 界
  have hDK : (D.map (algebraMap F K)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hdeg]
  have hφK3 : (kummerNormCharUnit (k := F) (K := K) φ.1) ^ 3 = 1 :=
    kummerNormCharUnit_pow_three φ.1 hφ3
  have hφK1 : (kummerNormCharUnit (k := F) (K := K) φ.1) ≠ 1 :=
    kummerNormCharUnit_ne_one φ.1 hφ1
  have hBQK : ∀ m : ℕ, 1 ≤ m →
      ‖BQ (kummerRes (kummerNormCharUnit (k := F) (K := K) φ.1)
          (D.map (algebraMap F K))) m‖
        ≤ (3 * d * p ^ r + 1) * Real.sqrt (Fintype.card K) ^ m + d := by
    intro m hm
    exact BQ_le_sqrt_gen_r (F := K) (D := D.map (algebraMap F K)) (d := d) (s := s) (r := r)
      p hDK hdmod hd2 hr1' hsr h2dn hcoll hse hr2 hp3 hcardK2s hφK3 hφK1 m hm
  -- 幂和界（`β_i = α_i^{2r}`）
  have hlen : (RpolyK φ D d).roots.toList.length = d - 1 := by
    rw [Multiset.length_toList, card_roots_RpolyK φ D hr1]
  haveI : Nonempty (Fin (RpolyK φ D d).roots.toList.length) :=
    ⟨⟨0, by rw [hlen]; omega⟩⟩
  have hS : ∀ m : ℕ, 1 ≤ m →
      ‖∑ i : Fin (RpolyK φ D d).roots.toList.length,
          ((alphaFamK φ D d i) ^ (2 * r)) ^ m‖
        ≤ ((3 * d * p ^ r + 1 + d : ℕ) : ℝ) * Real.sqrt (Fintype.card K) ^ m := by
    intro m hm
    haveI : NeZero m := ⟨by omega⟩
    have hpow : ∀ i : Fin (RpolyK φ D d).roots.toList.length,
        ((alphaFamK φ D d i) ^ (2 * r)) ^ m = (alphaFamK φ D d i) ^ (2 * r * m) := by
      intro i
      rw [← pow_mul]
    simp only [hpow]
    have hsum : (∑ i : Fin (RpolyK φ D d).roots.toList.length,
        (alphaFamK φ D d i) ^ (2 * r * m)) = -BQ (kummerRes φ.1 D) (2 * r * m) := by
      have h1 := sum_pow_alphaFamK φ D (r := d) (j := 2 * r * m - 1)
      have h2 := sum_pow_roots_K φ D hDpos (r := d) hr1 hvan (2 * r * m - 1)
      have hj : 2 * r * m - 1 + 1 = 2 * r * m := by
        have hpos : 1 ≤ 2 * r * m := by nlinarith
        omega
      rw [hj] at h1 h2
      rw [h1, h2]
    rw [hsum, norm_neg]
    have htower := BQ_tower_eq_gen_kummer (k := F) (K := K) (p := p) (N := 2 * r)
      (D := D) hcardK φ.1 m
    rw [← htower]
    have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card K) ^ m := by
      calc (1 : ℝ) = 1 ^ m := (one_pow m).symm
        _ ≤ Real.sqrt (Fintype.card K) ^ m := by
            apply pow_le_pow_left₀
            · norm_num
            · rw [Real.one_le_sqrt]
              exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
    have hd1 : (d : ℝ) ≤ d * Real.sqrt (Fintype.card K) ^ m := by
      have hd0 : (0 : ℝ) ≤ d := by positivity
      nlinarith
    push_cast
    calc ‖BQ (kummerRes (kummerNormCharUnit (k := F) (K := K) φ.1)
          (D.map (algebraMap F K))) m‖
        ≤ (3 * (d : ℝ) * p ^ r + 1) * Real.sqrt (Fintype.card K) ^ m + d := hBQK m hm
      _ ≤ (3 * (d : ℝ) * p ^ r + 1) * Real.sqrt (Fintype.card K) ^ m
            + d * Real.sqrt (Fintype.card K) ^ m := by linarith
      _ = (3 * (d : ℝ) * p ^ r + 1 + d) * Real.sqrt (Fintype.card K) ^ m := by ring
  -- 逐根上界（先换成 `Q = q^{2r}`）
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hS' : ∀ m : ℕ, 1 ≤ m →
      ‖∑ i : Fin (RpolyK φ D d).roots.toList.length,
          ((alphaFamK φ D d i) ^ (2 * r)) ^ m‖
        ≤ ((3 * d * p ^ r + 1 + d : ℕ) : ℝ)
            * Real.sqrt ((Fintype.card F : ℝ) ^ (2 * r)) ^ m := by
    intro m hm
    have h := hS m hm
    rwa [hcardK, Nat.cast_pow] at h
  have h := norm_le_sqrt_of_powerSum_bound
    (α := fun i => (alphaFamK φ D d i) ^ (2 * r))
    (C := ((3 * d * p ^ r + 1 + d : ℕ) : ℝ))
    (Q := ((Fintype.card F : ℝ) ^ (2 * r)))
    (by positivity) (by positivity) hS' i
  rw [norm_pow] at h
  rw [sqrt_pow_card (Fintype.card F : ℝ) (by positivity) (2 * r)] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _)
    (by omega : (2 * r) ≠ 0)).mp h

/-- **任意次数 Kummer L 的 RH（完全无参数限制）**：零点 `‖u‖² = q⁻¹`。 -/
theorem LpolyGenR_root_normSq_cubic_squarefree_all {D : F[X]} {d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0) (hsf : Squarefree D)
    {φ : Xm F 3} (hφ1 : φ.1 ≠ 1)
    {u : ℂ} (hu : (LpolyGenR φ D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  have hup : ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card F) :=
    norm_alphaFamK_le_sqrt_all p hD hdeg hd2 hdmod hp3 hφ1
  exact LpolyGenR_root_normSq_cubic_squarefree_RH p hD hdeg hd2 hdmod hsf hφ1 hup hu

/-- **临界线形式（完全无参数限制）**：`u = q^{-s}` 为零点 ⇒ `Re s = 1/2`。 -/
theorem LpolyGenR_critical_line_cubic_squarefree_all {D : F[X]} {d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0) (hsf : Squarefree D)
    {φ : Xm F 3} (hφ1 : φ.1 ≠ 1)
    {u s : ℂ} (hu : (LpolyGenR φ D d).eval u = 0)
    (hs : u = (Fintype.card F : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (LpolyGenR_root_normSq_cubic_squarefree_all p hD hdeg hd2 hdmod hp3 hsf hφ1 hu) hs

end Kummer
end FormalDerivativeRiemann
