import FormalDerivativeRiemann.KummerCubicCharAlign
import FormalDerivativeRiemann.KummerCubicCharSum
import FormalDerivativeRiemann.KummerTowerGen
import FormalDerivativeRiemann.KummerCubicBombieriParams
import FormalDerivativeRiemann.KummerNormOrthogonality

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 扭 L 的 Euler 系数平方根界（逻辑块 S9b）

设 `#F = p^{6k}`、`p ≡ 1 (mod 3)`、`D` 四次、`φ` 非平凡三次特征。则

`‖BQ (kummerRes φ D) n‖ ≤ (3p+1)(√#F)^n + 4`（∀ n ≥ 1）。

链条：
1. `sum_kummerChar_norm_eq_BQ`：`BQ_n` 是扩域 `K = F_{#F^n}` 上的特征和；
2. S9a `mulChar_eq_cubicChar`：把 `φ∘N` 对齐为 `cubicChar h ζ omega3`；
3. S8c-2 `cubicChar_sum_le_sqrt` 在 `K` 上（`#K = p^{6kn}`）给界；
4. `√#K = (√#F)^n`（`Real.sqrt_mul` 归纳）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `√(q^n) = (√q)^n`。 -/
theorem sqrt_pow_card (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    Real.sqrt (q ^ n) = Real.sqrt q ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hq m) q, ih, pow_succ]

/-- **Euler 系数平方根界**：`‖BQ_n‖ ≤ (3p+1)(√q)^n + 4`。 -/
theorem BQ_le_sqrt {D : F[X]} (hD : D.natDegree = 4)
    (p k : ℕ) [Fact p.Prime] [CharP F p] (hp1 : p % 3 = 1) (hk : 1 ≤ k)
    (hcard : Fintype.card F = p ^ (6 * k))
    {φ : MulChar Fˣ ℂ} (hφ3 : φ ^ 3 = 1) (hφ1 : φ ≠ 1) :
    ∀ n : ℕ, 1 ≤ n → ‖BQ (kummerRes φ D) n‖
      ≤ (3 * p + 1) * Real.sqrt (Fintype.card F) ^ n + 4 := by
  intro n hn
  classical
  haveI : NeZero n := ⟨by omega⟩
  let K := FiniteField.Extension F p n
  -- 基数关系
  have hcardK : Fintype.card K = Fintype.card F ^ n := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension (k := F) p n,
      ← Nat.card_eq_fintype_card]
  have hcardK6 : Fintype.card K = p ^ (6 * (k * n)) := by
    rw [hcardK, hcard, ← pow_mul]
    congr 1
    ring
  have h3dvdK : 3 ∣ Fintype.card K - 1 := by
    rw [hcardK6]
    exact three_dvd_pow_sub_one hp1 (6 * (k * n))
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
  have hDK : (D.map (algebraMap F K)).natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hD]
  -- S8c-2 在 `K` 上
  have hkn : 1 ≤ k * n := by
    have h0 : 0 < k * n := Nat.mul_pos (by omega) (by omega)
    omega
  have hbound := cubicChar_sum_le_sqrt (F := K) hωK h3K
    (D := D.map (algebraMap F K)) hDK p (k * n) hp1 hkn
    hcardK6 hgnc h hh h3h
  -- 装配
  calc ‖BQ (kummerRes φ D) n‖
      = ‖∑ x : K, cubicChar h ((g ^ h : Kˣ) : K) omega3
          ((D.map (algebraMap F K)).eval x)‖ := by
        rw [← hBQ, hsum_cubic]
    _ ≤ (3 * p + 1) * Real.sqrt (Fintype.card K : ℝ) + 4 := hbound
    _ = (3 * p + 1) * Real.sqrt (Fintype.card F) ^ n + 4 := by
        rw [hcardK, Nat.cast_pow, sqrt_pow_card (Fintype.card F : ℝ) (by positivity) n]

end Kummer
end FormalDerivativeRiemann
