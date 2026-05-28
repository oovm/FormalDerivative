import FormalDerivativeRiemann.KummerCubicCharSumGenR
import FormalDerivativeRiemann.KummerCubicBQBound
import FormalDerivativeRiemann.KummerCubicCharAlign

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 扭 L 的 Euler 系数界：一般参数 `(s,r)`（逻辑块 S37）

设 `#F = p^{2s}`（`s` 偶）、`D` 首一、`deg D = d`、`3 ∤ d`、`2 ≤ d`，
碰撞余量 `p^{s−r}(d(p^r−1)+1) > d²+2` 成立；`3 ∤ p`、`r` 偶。
则对全部 `n ≥ 1`：

`‖BQ_n‖ ≤ (3dp^r+1)(√q)^n + d`。

证明与 S32 相同：在扩域 `K = F_{q^n}`（`#K = p^{2sn}`，`s·n` 与 `r` 均偶）
上调用 S36 的特征和界，再经 `√#K = (√q)^n` 换算。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Euler 系数界（一般 `(s,r)`）**：`‖BQ_n‖ ≤ (3dp^r+1)(√q)^n + d`。 -/
theorem BQ_le_sqrt_gen_r {D : F[X]} {d s r : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hD : D.natDegree = d) (hd : d % 3 ≠ 0) (hd2 : 2 ≤ d)
    (hr : 1 ≤ r) (hsr : r ≤ s)
    (h2dn : 2 * d + 2 ≤ p ^ s)
    (hcoll : d ^ 2 + 2 < p ^ (s - r) * (d * (p ^ r - 1) + 1))
    (hse : 2 ∣ s) (hr2 : 2 ∣ r) (hp3 : p % 3 ≠ 0)
    (hcard : Fintype.card F = p ^ (2 * s))
    {φ : MulChar Fˣ ℂ} (hφ3 : φ ^ 3 = 1) (hφ1 : φ ≠ 1) :
    ∀ n : ℕ, 1 ≤ n → ‖BQ (kummerRes φ D) n‖
      ≤ (3 * d * p ^ r + 1) * Real.sqrt (Fintype.card F) ^ n + d := by
  intro n hn
  classical
  haveI : NeZero n := ⟨by omega⟩
  let K := FiniteField.Extension F p n
  -- 基数关系
  have hcardK : Fintype.card K = Fintype.card F ^ n := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p n,
      ← Nat.card_eq_fintype_card]
  have hcardK6 : Fintype.card K = p ^ (2 * (s * n)) := by
    rw [hcardK, hcard, ← pow_mul]
    congr 1
    ring
  have h3dvdK : 3 ∣ Fintype.card K - 1 := by
    rw [hcardK6]
    exact three_dvd_pow_two_mul_sub_one hp3 (s * n)
  -- `K` 内的本原三次单位根与 `char ≠ 3`
  obtain ⟨ωK, hωK⟩ := exists_primitiveCubeRoot (F := K) h3dvdK
  have h3K : (3 : K) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : K) = 0 := h0
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp h0'
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
    · have h2 := (Fact.out : Nat.Prime p).two_le
      omega
    · omega
  -- `h = (#K − 1)/3`
  set h : ℕ := (Fintype.card K - 1) / 3 with hhdef
  have h3h : 3 * h = Fintype.card K - 1 := by
    rw [hhdef]
    exact Nat.mul_div_cancel' h3dvdK
  have hh : 0 < h := by
    have h2 : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  -- `ψ = φ∘N` 在非零处的立方为 1
  have hψ3 : ∀ a : K, a ≠ 0 → (kummerNormChar φ) a ^ 3 = 1 := by
    intro a ha
    obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr ha
    rw [kummerNormChar_apply_unit (k := F) (K := K) φ u]
    set v : Fˣ := Units.map (Algebra.norm F) u with hv
    have h3 := congrArg (fun χ : MulChar Fˣ ℂ => χ v) hφ3
    rw [MulChar.pow_apply' φ (by norm_num) v,
      MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨v⁻¹, mul_inv_cancel v⟩)] at h3
    exact h3
  -- `ψ` 非平凡 ⇒ 存在非零处取不到 `1`
  have hψne : kummerNormChar φ ≠ 1 := kummerNormChar_ne_one (k := F) (K := K) φ hφ1
  have hex : ∃ a : K, a ≠ 0 ∧ kummerNormChar φ a ≠ 1 := by
    by_contra h
    push_neg at h
    apply hψne
    apply MulChar.ext
    intro u
    rw [h (u : K) (Units.ne_zero u), MulChar.one_apply (Units.isUnit u)]
  have hexg : ∃ g : Kˣ, kummerNormChar φ (g : K) = omega3 := by
    obtain ⟨a, ha0, ha⟩ := hex
    have ha3 : (kummerNormChar φ a) ^ 3 = 1 := hψ3 a ha0
    rcases complex_cube_root_trichotomy ha3 with h1 | h1 | h1
    · exact absurd h1 ha
    · exact ⟨Units.mk0 a ha0, by simpa using h1⟩
    · refine ⟨Units.mk0 a ha0 ^ 2, ?_⟩
      rw [Units.val_pow_eq_pow_val, map_pow,
        show ((Units.mk0 a ha0 : Kˣ) : K) = a from rfl, h1]
      calc (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 := by ring
        _ = omega3 := by rw [omega3_cube, one_mul]
  obtain ⟨g, hg⟩ := hexg
  -- `g` 非立方
  have hgnc : ¬∃ u : Kˣ, u ^ 3 = g := by
    rintro ⟨u, hu⟩
    have h1 : kummerNormChar φ ((u : K) ^ 3) = 1 := by
      rw [map_pow]
      exact hψ3 (u : K) (Units.ne_zero u)
    have h2 : kummerNormChar φ (g : K) = 1 := by
      rw [show (g : K) = (u : K) ^ 3 from by
        rw [← hu, Units.val_pow_eq_pow_val]]
      exact h1
    rw [h2] at hg
    exact omega3_ne_one hg.symm
  -- 对齐
  have halign := mulChar_eq_cubicChar (F := K) hωK h3K (ψ := kummerNormChar φ) hψ3 hg hh h3h
  -- BQ 读数与对齐后的特征和
  have hBQ : (∑ x : K, kummerChar φ (Algebra.norm F (aeval x D)))
      = BQ (kummerRes φ D) n :=
    sum_kummerChar_norm_eq_BQ (k := F) (K := K) φ D n hn hcardK
  have hsum_cubic : (∑ x : K, kummerChar φ (Algebra.norm F (aeval x D)))
      = ∑ x : K, cubicChar h ((g ^ h : Kˣ) : K) omega3
          ((D.map (algebraMap F K)).eval x) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [← kummerNormChar_apply (k := F) (K := K) φ (aeval x D)]
    rw [halign (aeval x D)]
    congr 1
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  -- 扩域上的次数
  have hDK : (D.map (algebraMap F K)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hD]
  -- 一般参数条件在 `s·n` 处
  have hsn : s ≤ s * n := by
    calc s = s * 1 := by ring
      _ ≤ s * n := Nat.mul_le_mul_left s hn
  have hsr' : r ≤ s * n := le_trans hsr hsn
  have h2dn' : 2 * d + 2 ≤ p ^ (s * n) := by
    refine h2dn.trans ?_
    exact Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hsn
  have hcoll' : d ^ 2 + 2 < p ^ (s * n - r) * (d * (p ^ r - 1) + 1) := by
    have hp1 : p ^ (s - r) ≤ p ^ (s * n - r) :=
      Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos (Nat.sub_le_sub_right hsn r)
    exact lt_of_lt_of_le hcoll (Nat.mul_le_mul_right _ hp1)
  have heven1 : 2 ∣ s * n - r := by
    obtain ⟨a, ha⟩ := hse
    obtain ⟨b, hb⟩ := hr2
    exact ⟨a * n - b, by rw [ha, hb, Nat.mul_sub]; ring⟩
  have heven2 : 2 ∣ s * n + r := by
    obtain ⟨a, ha⟩ := hse
    obtain ⟨b, hb⟩ := hr2
    exact ⟨a * n + b, by rw [ha, hb]; ring⟩
  have h3j' : 3 ∣ p ^ (s * n - r) - 1 := by
    obtain ⟨m, hm⟩ := heven1
    rw [hm]
    exact three_dvd_pow_two_mul_sub_one hp3 m
  have h3E' : 3 ∣ p ^ (s * n + r) - 1 := by
    obtain ⟨m, hm⟩ := heven2
    rw [hm]
    exact three_dvd_pow_two_mul_sub_one hp3 m
  -- S36 在 `K` 上
  have hbound := cubicChar_sum_le_sqrt_gen_r (F := K) (s := s * n) (r := r)
    hωK h3K p hDK hd hd2 hr hsr' h2dn' hcoll' h3j' h3E' hcardK6 hgnc h hh h3h
  -- 装配
  calc ‖BQ (kummerRes φ D) n‖
      = ‖∑ x : K, cubicChar h ((g ^ h : Kˣ) : K) omega3
          ((D.map (algebraMap F K)).eval x)‖ := by
        rw [← hBQ, hsum_cubic]
    _ ≤ (3 * d * p ^ r + 1) * Real.sqrt (Fintype.card K : ℝ) + d := hbound
    _ = (3 * d * p ^ r + 1) * Real.sqrt (Fintype.card F) ^ n + d := by
        rw [hcardK, Nat.cast_pow, sqrt_pow_card (Fintype.card F : ℝ) (by positivity) n]

end Kummer
end FormalDerivativeRiemann
