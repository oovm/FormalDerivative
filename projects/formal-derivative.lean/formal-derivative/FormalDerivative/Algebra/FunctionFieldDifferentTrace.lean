import FormalDerivative.Algebra.FunctionFieldConductorFull
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# 迹对偶包含推出锐局部界（去 conductor 损失第二块）

本文件把「真实局部界」的剩余数学缺口精确化为一条迹积分性陈述：

`∀ b ∈ O_K, Tr_{K/F(X)}(D z · b) ∈ F[X]`（即 `D z ∈ 1ᵛ`，迹对偶）。

由 Mathlib 的 `differentIdeal` 迹对偶刻画
（`coeIdeal_differentIdeal`：`𝔇 = (dual 1)⁻¹`），该陈述等价于 `D z ∈ 𝔇⁻¹`，
从而对每个有限位置 `P` 推出锐局部界

`ord_P(D z) ≥ −v_P(𝔇)`，

不含任何 conductor 损失。证明路线：

1. 迹对偶包含给出：对一切 `δ ∈ 𝔇`，`D z · δ` 整（属于 `O_K`）；
2. 取 `δ ∈ 𝔇` 使 `v_P(δ) = v_P(𝔇)`（Dedekind 理想的重数可精确实现）；
3. 于是 `ord_P(D z) + v_P(𝔇) = ord_P(D z · δ) ≥ 0`。

## 与已有结果的关系

- `trace_derivative_mul`（T1）给出 `Tr(Dz·b) + Tr(z·Db) = D(Tr(zb)) ∈ F[X]`，
  即对称部分已积分；反对称部分的积分性正是本文件假设的迹积分性。
- `placeOrder_derivative_ge_neg_enlargedDifferentExponent` 是 conductor 校正版本
  （损失 `2·v_P(c)`）；本文件在迹积分性成立时给出无损失版本。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-! ## 迹对偶与不同 -/

/-- `dual 1` 是 `𝔇` 的逆（由 `coeIdeal_differentIdeal` 取逆）。 -/
theorem dual_one_eq_differentIdeal_inv :
    FractionalIdeal.dual F[X] F⟮X⟯ (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) =
      (differentIdeal F[X] (ringOfIntegers F K) :
        FractionalIdeal (ringOfIntegers F K)⁰ K)⁻¹ := by
  calc FractionalIdeal.dual F[X] F⟮X⟯ (1 : FractionalIdeal (ringOfIntegers F K)⁰ K)
      = ((FractionalIdeal.dual F[X] F⟮X⟯
          (1 : FractionalIdeal (ringOfIntegers F K)⁰ K))⁻¹)⁻¹ := (inv_inv _).symm
    _ = (differentIdeal F[X] (ringOfIntegers F K) :
          FractionalIdeal (ringOfIntegers F K)⁰ K)⁻¹ := by
        rw [← coeIdeal_differentIdeal F[X] F⟮X⟯ K (ringOfIntegers F K)]

/-- `𝔇` 作为分式理想非零。 -/
theorem differentIdeal_coe_ne_zero :
    (differentIdeal F[X] (ringOfIntegers F K) :
      FractionalIdeal (ringOfIntegers F K)⁰ K) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot' F K)

/-- 存在 `δ ∈ 𝔇` 使 `ord_P(δ) = v_P(𝔇)`（重数的精确实现）。 -/
theorem exists_mem_differentIdeal_placeOrder_eq (P : FinitePlace F K) :
    ∃ δ : ringOfIntegers F K, δ ≠ 0 ∧ δ ∈ differentIdeal F[X] (ringOfIntegers F K) ∧
      placeOrder F K P (algebraMap (ringOfIntegers F K) K δ) =
        (differentExponent F K P : ℤ) := by
  classical
  have hfin : FiniteMultiplicity P.asIdeal (differentIdeal F[X] (ringOfIntegers F K)) :=
    FiniteMultiplicity.of_not_isUnit (Ideal.isUnit_iff.not.mpr P.isPrime.ne_top)
      (differentIdeal_ne_bot' F K)
  -- `P^(v+1) ∤ 𝔇`
  have hlt : multiplicity P.asIdeal (differentIdeal F[X] (ringOfIntegers F K)) <
      differentExponent F K P + 1 := by
    rw [differentExponent]
    exact Nat.lt_succ_self _
  have hnot : ¬ P.asIdeal ^ (differentExponent F K P + 1) ∣
      differentIdeal F[X] (ringOfIntegers F K) :=
    hfin.multiplicity_lt_iff_not_dvd.mp hlt
  have hnotle : ¬ differentIdeal F[X] (ringOfIntegers F K) ≤
      P.asIdeal ^ (differentExponent F K P + 1) := by
    rwa [Ideal.dvd_iff_le] at hnot
  obtain ⟨δ, hδmem, hδnot⟩ := Set.not_subset.mp hnotle
  have hδ0 : δ ≠ 0 := fun h => hδnot (h ▸ Ideal.zero_mem _)
  -- `P^v ∣ (δ)`
  have hvdvd : P.asIdeal ^ differentExponent F K P ∣ differentIdeal F[X] (ringOfIntegers F K) := by
    rw [differentExponent]
    exact pow_multiplicity_dvd P.asIdeal _
  have hδP : δ ∈ P.asIdeal ^ differentExponent F K P := (Ideal.dvd_iff_le.mp hvdvd) hδmem
  have hpow : P.asIdeal ^ differentExponent F K P ∣ Ideal.span {δ} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hδP)
  have hpow' : ¬ P.asIdeal ^ (differentExponent F K P + 1) ∣ Ideal.span {δ} := fun hdiv =>
    hδnot ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdiv))
  have hmult : multiplicity P.asIdeal (Ideal.span {δ}) = differentExponent F K P :=
    multiplicity_eq_of_dvd_of_not_dvd hpow hpow'
  exact ⟨δ, hδ0, hδmem, by rw [placeOrder_algebraMap_eq_multiplicity F K P hδ0, hmult]⟩

/-! ## 迹对偶包含推出锐局部界 -/

/-- **迹对偶成员推出锐局部界**：若 `x` 与 `O_K` 的迹积全在 `F[X]` 中，则
`ord_P(x) ≥ −v_P(𝔇)`。 -/
theorem placeOrder_ge_neg_differentExponent_of_mem_traceDual
    {x : K} (hx0 : x ≠ 0)
    (hx : x ∈ Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K))
    (P : FinitePlace F K) :
    placeOrder F K P x ≥ -(differentExponent F K P : ℤ) := by
  classical
  -- 转到分式理想 `dual 1`
  have hxsub : x ∈ (FractionalIdeal.dual F[X] F⟮X⟯
      (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) : Submodule (ringOfIntegers F K) K) := by
    rwa [FractionalIdeal.coeToSubmodule_dual_one]
  have hxdual : x ∈ FractionalIdeal.dual F[X] F⟮X⟯
      (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) :=
    FractionalIdeal.mem_coeToSubmodule.mp hxsub
  rw [dual_one_eq_differentIdeal_inv] at hxdual
  -- 与 `𝔇` 的乘积全整
  have hmem : ∀ y ∈ (differentIdeal F[X] (ringOfIntegers F K) :
        FractionalIdeal (ringOfIntegers F K)⁰ K),
      x * y ∈ (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) :=
    (FractionalIdeal.mem_inv_iff (differentIdeal_coe_ne_zero F K)).mp hxdual
  -- 精确重数生成元
  obtain ⟨δ, hδ0, hδmem, hδplace⟩ := exists_mem_differentIdeal_placeOrder_eq F K P
  have hδK : (algebraMap (ringOfIntegers F K) K δ) ≠ 0 := fun h =>
    hδ0 (IsFractionRing.injective (ringOfIntegers F K) K (by simpa using h))
  -- δ 作为分式理想的成员
  have hδfrac : (algebraMap (ringOfIntegers F K) K δ) ∈
      (differentIdeal F[X] (ringOfIntegers F K) :
        FractionalIdeal (ringOfIntegers F K)⁰ K) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨δ, hδmem, rfl⟩
  -- 乘积整
  have hprod : x * (algebraMap (ringOfIntegers F K) K δ) ∈
      (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) := hmem _ hδfrac
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (ringOfIntegers F K))).mp hprod
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb
    exact mul_ne_zero hx0 hδK hb.symm
  have hnonneg : 0 ≤ placeOrder F K P (x * algebraMap (ringOfIntegers F K) K δ) := by
    rw [← hb, placeOrder_algebraMap_eq_multiplicity F K P hb0]
    exact Nat.cast_nonneg _
  rw [placeOrder_mul F K P hx0 hδK] at hnonneg
  rw [hδplace] at hnonneg
  omega

/-- **导数锐局部界（迹积分性形式）**：若 `D z` 与 `O_K` 的迹积全在 `F[X]` 中，
则 `ord_P(D z) ≥ −v_P(𝔇)`。这是 `placeOrder_derivative_ge_neg_enlargedDifferentExponent`
去掉 conductor 损失后的版本。 -/
theorem placeOrder_derivative_ge_neg_differentExponent_of_trace_integral
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (z : ringOfIntegers F K)
    (h : ∀ b : ringOfIntegers F K,
      Algebra.trace F⟮X⟯ K (D (z : K) * (b : K)) ∈ (algebraMap F[X] F⟮X⟯).range)
    (P : FinitePlace F K) :
    placeOrder F K P (D (z : K)) ≥ -(differentExponent F K P : ℤ) := by
  classical
  by_cases hz : D (z : K) = 0
  · rw [hz, placeOrder_zero]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · refine placeOrder_ge_neg_differentExponent_of_mem_traceDual F K hz ?_ P
    rw [Submodule.mem_traceDual]
    intro a ha
    -- `a ∈ 1 = O_K`，写成 `algebraMap b`
    obtain ⟨b, rfl⟩ := (Submodule.mem_one.mp ha)
    rw [Algebra.traceForm_apply]
    exact h b

end

end FormalDerivative
