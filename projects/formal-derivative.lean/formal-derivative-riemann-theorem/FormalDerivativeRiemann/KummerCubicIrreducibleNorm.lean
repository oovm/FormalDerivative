import FormalDerivativeRiemann.KummerCubicGeneralLFactor
import FormalDerivativeRiemann.KummerEuler

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 不可约三次的模长 `‖1 + A_1‖ = √q`（逻辑块 S5d-2b）

把不可约三次 `D` 基变换到 `K = F_{q³}`（`D` 在 `K` 上分裂），用 S4 的
Jacobi 模长取得 `‖1 + A_1^K‖ = q^{3/2}`，再把 `A_1^K` 读回底层：

* `kummerNormCharUnit`：`φ ∘ N_{K/k}` 作为 `MulChar Kˣ ℂ`，
  `kummerChar_kummerNormCharUnit` 把它的零延拓与 S5d-0 的 `kummerNormChar` 对齐；
* `AQ_one_map_eq_BQ_three`：`A_1^K = BQ_k(kummerRes φ D) 3`
  （`sum_kummerChar_norm_eq_BQ`，`j = 3`）；
* `BQ_three_cubic_irreducible`：二次 Newton 递推 + `A_2 = −(1+A_1)` 给出
  `1 + BQ(3) = (1+A_1)³`；
* `norm_one_add_AQ_one_cubic_irreducible`：`‖1 + A_1‖ = √q`。

这样 S5c-1 的 `LaffSplit_root` 对**任意**首一三次 `D` 可用（分裂情形已有 S4，
不可约情形由本块补齐），S5c-2 的临界线定理随即可推广到全部三次 `D`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-! ## `φ ∘ N` 作为 `Kˣ` 上的乘法特征 -/

/-- `φ ∘ N_{K/k}` 视为 `MulChar Kˣ ℂ`。 -/
noncomputable def kummerNormCharUnit (φ : MulChar kˣ ℂ) : MulChar Kˣ ℂ :=
  MulChar.mk (φ.toMonoidHom.comp (Units.map (Algebra.norm k))) (by
    intro a ha
    exact absurd (isUnit_iff_exists_inv.mpr ⟨a⁻¹, mul_inv_cancel a⟩) ha)

theorem kummerNormCharUnit_apply (φ : MulChar kˣ ℂ) (u : Kˣ) :
    kummerNormCharUnit (k := k) (K := K) φ u = φ (Units.map (Algebra.norm k) u) :=
  rfl

/-- 零延拓与 S5d-0 的 `kummerNormChar` 一致。 -/
theorem kummerChar_kummerNormCharUnit (φ : MulChar kˣ ℂ) (x : K) :
    kummerChar (kummerNormCharUnit (k := k) (K := K) φ) x
      = kummerNormChar (k := k) (K := K) φ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [kummerChar_zero]
    simp [kummerNormChar, MulChar.ofUnitHom]
  · obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr hx
    rw [kummerChar_apply_unit, kummerNormChar_apply_unit]
    rfl

/-- `(φ∘N)³ = 1`。 -/
theorem kummerNormCharUnit_pow_three (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) :
    kummerNormCharUnit (k := k) (K := K) φ ^ 3 = 1 := by
  apply MulChar.ext'
  intro u
  rw [MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0) u, kummerNormCharUnit_apply]
  have h2 := DFunLike.congr_fun hφ3 (Units.map (Algebra.norm k) u)
  rw [MulChar.pow_apply' φ (by norm_num : (3 : ℕ) ≠ 0)
    (Units.map (Algebra.norm k) u),
    MulChar.one_apply (R := kˣ) (R' := ℂ) (x := (Units.map (Algebra.norm k) u))
      (isUnit_iff_exists_inv.mpr ⟨(Units.map (Algebra.norm k) u)⁻¹, mul_inv_cancel _⟩)] at h2
  rw [h2]
  exact (MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨u⁻¹, mul_inv_cancel u⟩)).symm

/-- `φ ≠ 1 ⇒ φ∘N ≠ 1`（范数在单位群上满射）。 -/
theorem kummerNormCharUnit_ne_one (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) :
    kummerNormCharUnit (k := k) (K := K) φ ≠ 1 := by
  intro h
  apply hφ1
  ext v
  obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective k K v
  have h1 : kummerNormCharUnit (k := k) (K := K) φ u = 1 := by
    have h2 := DFunLike.congr_fun h u
    rwa [MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨u⁻¹, mul_inv_cancel u⟩)] at h2
  rw [kummerNormCharUnit_apply] at h1
  rw [← hu, h1, MulChar.one_apply (R := kˣ) (R' := ℂ)
    (x := (Units.map (Algebra.norm k) u))
    (isUnit_iff_exists_inv.mpr ⟨(Units.map (Algebra.norm k) u)⁻¹, mul_inv_cancel _⟩)]

/-! ## `A_1^K = BQ_k(3)` -/

/-- 基变换到 `K = F_{q³}` 后，`A_1^K` 等于底层的三次幂和读数 `BQ_k(3)`。 -/
theorem AQ_one_map_eq_BQ_three (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 3)
    (φ : MulChar kˣ ℂ) (hφ3 : φ ^ 3 = 1) :
    AQ (kummerRes (kummerNormCharUnit (k := k) (K := FiniteField.Extension k p 3) φ)
        (D.map (algebraMap k (FiniteField.Extension k p 3)))) 1
      = BQ (kummerRes φ D) 3 := by
  classical
  have hcard : Fintype.card (FiniteField.Extension k p 3) = Fintype.card k ^ 3 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  obtain ⟨a, b, c, hab, hac, hbc, hfac⟩ :=
    exists_roots_cubic (k := k) (K := FiniteField.Extension k p 3) hcard hD hirr hdeg
  have hφK3 := kummerNormCharUnit_pow_three (K := FiniteField.Extension k p 3) φ hφ3
  have hsum := AQ_one_split_cubic_eq_sum (k := FiniteField.Extension k p 3)
    hab hac hbc (kummerNormCharUnit (k := k) (K := FiniteField.Extension k p 3) φ) hφK3
  rw [hfac, hsum]
  have hterm : ∀ x : FiniteField.Extension k p 3,
      kummerChar (kummerNormCharUnit (k := k) (K := FiniteField.Extension k p 3) φ)
          ((x - a) * (x - b) * (x - c))
        = kummerChar φ (Algebra.norm k (aeval x D)) := by
    intro x
    have hxD : (x - a) * (x - b) * (x - c) = Polynomial.aeval x D := by
      rw [← Polynomial.aeval_map_algebraMap (FiniteField.Extension k p 3) x D, hfac]
      simp
    rw [hxD, kummerChar_kummerNormCharUnit, kummerNormChar_apply]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  exact sum_kummerChar_norm_eq_BQ (K := FiniteField.Extension k p 3) φ D 3
    (by norm_num) hcard

/-! ## 三次幂和：`1 + BQ(3) = (1+A_1)³` -/

/-- 不可约三次的幂和读数：`1 + BQ(3) = (1 + A_1)³`。 -/
theorem BQ_three_cubic_irreducible (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 3)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1) :
    1 + BQ (kummerRes φ D) 3 = (1 + AQ (kummerRes φ D) 1) ^ 3 := by
  classical
  have hpos : 0 < D.natDegree := by rw [hdeg]; norm_num
  have hχ1 : kummerRes φ D 1 = 1 := kummerRes_one φ D
  have hχmul : ∀ P Q : k[X],
      kummerRes φ D (P * Q) = kummerRes φ D P * kummerRes φ D Q :=
    fun P Q => kummerRes_mul φ D P Q hpos
  have hvan : ∀ n : ℕ, 3 ≤ n → AQ (kummerRes φ D) n = 0 :=
    fun n hn => AQ_cubic_irreducible_eq_zero hD hirr hdeg φ hφ1 hφ3 hn
  have hsum0 : AQ (kummerRes φ D) 0 + AQ (kummerRes φ D) 1 + AQ (kummerRes φ D) 2 = 0 :=
    AQ_zero_add_one_add_two_cubic_irreducible hD hirr hdeg φ hφ1 hφ3
  obtain ⟨hB1, hB2, hrec⟩ := BQ_quadratic_of_AQ_zero (kummerRes φ D) hχ1 hχmul
    (a := AQ (kummerRes φ D) 1) (b := AQ (kummerRes φ D) 2) rfl rfl hvan
  have hA0 : AQ (kummerRes φ D) 0 = 1 := AQ_zero _ hχ1
  have hb : AQ (kummerRes φ D) 2 = -(1 + AQ (kummerRes φ D) 1) := by
    rw [hA0] at hsum0
    linear_combination hsum0
  have h3 := hrec 3 (by norm_num)
  rw [h3, show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
    hB1, hB2, hb]
  ring

/-! ## 模长：`‖1 + A_1‖ = √q` -/

/-- **不可约三次的模长**：`‖1 + A_1‖ = √q`（Hasse 界的 Jacobi 来源）。 -/
theorem norm_one_add_AQ_one_cubic_irreducible (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : k[X]} (hD : D.Monic) (hirr : Irreducible D) (hdeg : D.natDegree = 3)
    (φ : MulChar kˣ ℂ) (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1) :
    ‖1 + AQ (kummerRes φ D) 1‖ = Real.sqrt (Fintype.card k) := by
  classical
  have hcard : Fintype.card (FiniteField.Extension k p 3) = Fintype.card k ^ 3 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  obtain ⟨a, b, c, hab, hac, hbc, hfac⟩ :=
    exists_roots_cubic (k := k) (K := FiniteField.Extension k p 3) hcard hD hirr hdeg
  have hφK1 : kummerNormCharUnit (k := k) (K := FiniteField.Extension k p 3) φ ≠ 1 :=
    kummerNormCharUnit_ne_one φ hφ1
  have hφK3 := kummerNormCharUnit_pow_three (K := FiniteField.Extension k p 3) φ hφ3
  have hK := norm_one_add_AQ_one_split_cubic (k := FiniteField.Extension k p 3)
    hab hac hbc (kummerNormCharUnit (k := k) (K := FiniteField.Extension k p 3) φ) hφK1 hφK3
  rw [← hfac] at hK
  have hA1K := AQ_one_map_eq_BQ_three (p := p) hD hirr hdeg φ hφ3
  rw [hA1K] at hK
  have hBQ3 := BQ_three_cubic_irreducible (p := p) hD hirr hdeg φ hφ1 hφ3
  have hnormCube : ‖(1 + AQ (kummerRes φ D) 1) ^ 3‖
      = Real.sqrt ((Fintype.card k : ℝ) ^ 3) := by
    rw [← hBQ3, hK]
    congr 1
    rw [hcard]
    push_cast
    ring
  have hcube : ‖1 + AQ (kummerRes φ D) 1‖ ^ 3
      = (Real.sqrt (Fintype.card k : ℝ)) ^ 3 := by
    rw [← norm_pow, hnormCube]
    have hq : (0 : ℝ) ≤ (Fintype.card k : ℝ) := by positivity
    have hs1 : Real.sqrt ((Fintype.card k : ℝ))^2 = (Fintype.card k : ℝ) := Real.sq_sqrt hq
    have hs2 : Real.sqrt (((Fintype.card k : ℝ))^3)^2 = ((Fintype.card k : ℝ))^3 :=
      Real.sq_sqrt (by positivity)
    refine (pow_left_inj₀ (by positivity) (by positivity)
      (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    rw [hs2, show ((Real.sqrt (Fintype.card k : ℝ))^3)^2
        = ((Real.sqrt (Fintype.card k : ℝ))^2)^3 by ring, hs1]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _)
    (by norm_num : (3 : ℕ) ≠ 0)).mp hcube

end Kummer
end FormalDerivativeRiemann
