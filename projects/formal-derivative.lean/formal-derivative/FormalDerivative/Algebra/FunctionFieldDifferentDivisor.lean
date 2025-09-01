import FormalDerivative.Algebra.FunctionFieldPlace
import FormalDerivative.Algebra.FunctionFieldComplete
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# 分歧理想与典范除子（导子化路线第一块）

Mason–Stothers 的逐点局部不等式需要把每个有限位置处的「重数 − 1」型修正项
组织成一个有限的除子。本文件用 Mathlib 的 `differentIdeal`（分歧理想）实现这一点：

* `differentExponent F K P`：位置 `P` 在分歧理想中的重数；
* `ramificationIndex F K P`：位置 `P` 在 `F[X]` 下方理想的分裂重数；
* `differentExponent_ge_ramificationIndex_sub_one`：核心局部不等式
  `v_P(𝔇) ≥ e_P − 1`，由 `pow_sub_one_dvd_differentIdeal` 得到；
* `differentDivisor F K`：把分歧理想分解为位置上的除子，是后续
  `mason_of_local_bounds` 中 `hE`（除子次数上界）的候选来源。

可分性 `Algebra.IsSeparable (FractionRing F[X]) (FractionRing O_K)` 通过
`FractionRing.algEquiv` 沿 `F⟮X⟯ ≃ Frac F[X]`、`K ≃ Frac O_K` 用
`Algebra.IsSeparable.of_equiv_equiv` 从环境假设传输得到。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 400000

/-! ## 整数环扩张的实例基础设施 -/

/-- 代数映射 `F[X] → O_K` 忠实：整数环的代数映射单。
`FaithfulSMul` 是 `FractionRing.liftAlgebra` 合成 `Frac F[X] → Frac O_K`
代数结构的前提。 -/
noncomputable instance functionFieldIntegersFaithfulSMul :
    FaithfulSMul F[X] (ringOfIntegers F K) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (ringOfIntegers.algebraMap_injective F K)

/-- 整数环 `O_K` 作为 `F[X]`-模无挠：代数映射单且 `O_K` 为整环。
`differentIdeal` 的定义需要该实例。 -/
noncomputable instance functionFieldIntegersIsTorsionFree :
    Module.IsTorsionFree F[X] (ringOfIntegers F K) :=
  Module.IsTorsionFree.of_smul_eq_zero fun p r h => by
    rw [Algebra.smul_def] at h
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h with h1 | h2
    · exact Or.inl (ringOfIntegers.algebraMap_injective F K (by simpa using h1))
    · exact Or.inr h2

/-- 分式域扩张 `Frac O_K / Frac F[X]` 的可分性：沿两个分式域等价
`F⟮X⟯ ≃ Frac F[X]`、`K ≃ Frac O_K` 从 `Algebra.IsSeparable F⟮X⟯ K` 传输。
这是把 `differentIdeal` 的全部定理接入函数域设置的关键桥。 -/
noncomputable instance functionFieldFractionRingIsSeparable :
    Algebra.IsSeparable (FractionRing F[X]) (FractionRing (ringOfIntegers F K)) :=
  Algebra.IsSeparable.of_equiv_equiv
    (FractionRing.algEquiv F[X] F⟮X⟯).symm.toRingEquiv
    (FractionRing.algEquiv (ringOfIntegers F K) K).symm.toRingEquiv
    (by
      ext x
      exact IsFractionRing.algEquiv_commutes
        (FractionRing.algEquiv F[X] F⟮X⟯).symm
        (FractionRing.algEquiv (ringOfIntegers F K) K).symm x)

/-! ## 分歧理想与局部重数 -/

/-- 函数域扩张 `O_K / F[X]` 的分歧理想。 -/
noncomputable abbrev differentIdeal' : Ideal (ringOfIntegers F K) :=
  differentIdeal F[X] (ringOfIntegers F K)

/-- 有限位置 `P` 在分歧理想中的重数（典范除子的有限分量）。 -/
noncomputable def differentExponent (P : FinitePlace F K) : ℕ :=
  multiplicity P.asIdeal (differentIdeal F[X] (ringOfIntegers F K))

/-- 有限位置 `P` 对 `F[X]` 的分裂重数：`P` 在下方素理想 `p = P ∩ F[X]`
的原像理想中的重数。 -/
noncomputable def ramificationIndex (P : FinitePlace F K) : ℕ :=
  multiplicity P.asIdeal
    (Ideal.map (algebraMap F[X] (ringOfIntegers F K))
      (Ideal.comap (algebraMap F[X] (ringOfIntegers F K)) P.asIdeal))

/-- 分歧理想非零：可分扩张的分歧理想总是非零理想。 -/
theorem differentIdeal_ne_bot' : differentIdeal' F K ≠ ⊥ := by
  simpa [differentIdeal'] using
    (differentIdeal_ne_bot : differentIdeal F[X] (ringOfIntegers F K) ≠ ⊥)

/-- **核心局部不等式**：每个有限位置处分歧理想的重数至少为分裂重数减一，
`v_P(𝔇) ≥ e_P − 1`。

证明路线：令 `p = P ∩ F[X]`。整性给出 `p ≠ ⊥`（`under_ne_bot_of_integral_mem`）；
`F[X]` 满足 `DimensionLEOne` 故非零素理想极大；`P ^ e ∣ p.map`（`e` 为 `P` 在
`p.map` 中的重数）代入 `pow_sub_one_dvd_differentIdeal` 得 `P ^ (e-1) ∣ 𝔇`，
再用 `FiniteMultiplicity.le_multiplicity_of_pow_dvd` 转化为重数不等式。 -/
theorem differentExponent_ge_ramificationIndex_sub_one (P : FinitePlace F K) :
    differentExponent F K P ≥ ramificationIndex F K P - 1 := by
  set i : F[X] →+* ringOfIntegers F K := algebraMap F[X] (ringOfIntegers F K) with hi
  set p : Ideal F[X] := P.asIdeal.comap i with hp
  have hp_prime : p.IsPrime := P.isPrime.comap i
  have hp_ne_bot : p ≠ ⊥ := by
    obtain ⟨x, hxP, hx0⟩ : ∃ x, x ∈ P.asIdeal ∧ x ≠ 0 := by
      by_contra! h
      apply P.ne_bot
      rw [Submodule.eq_bot_iff]
      intro y hy
      exact h y hy
    have hint : IsIntegral F[X] x := IsIntegralClosure.isIntegral F[X] K x
    exact Ideal.under_ne_bot_of_integral_mem hx0 hxP hint
  haveI : p.IsMaximal := Ideal.IsPrime.isMaximal hp_prime hp_ne_bot
  set e : ℕ := ramificationIndex F K P with he
  have hP : P.asIdeal ^ e ∣ p.map i := pow_multiplicity_dvd P.asIdeal (p.map i)
  have hD : P.asIdeal ^ (e - 1) ∣ differentIdeal F[X] (ringOfIntegers F K) :=
    pow_sub_one_dvd_differentIdeal F[X] P.asIdeal e hp_ne_bot hP
  have hfin : FiniteMultiplicity P.asIdeal (differentIdeal F[X] (ringOfIntegers F K)) :=
    FiniteMultiplicity.of_not_isUnit
      (Ideal.isUnit_iff.not.mpr P.isPrime.ne_top)
      (differentIdeal_ne_bot' F K)
  have hle : e - 1 ≤ multiplicity P.asIdeal (differentIdeal F[X] (ringOfIntegers F K)) :=
    hfin.le_multiplicity_of_pow_dvd hD
  simpa [differentExponent, he] using hle

/-! ## 典范除子 -/

variable [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 典范除子：有限位置处取分歧理想的重数，无穷远位置处取零。
支撑有限来自 `Ideal.finite_factors`（分歧理想非零）。这是 `mason_of_local_bounds`
中 `hE`（除子次数上界）的候选来源：`deg differentDivisor` 给出 Mason 不等式的
几何修正项。 -/
noncomputable def differentDivisor : Place F K →₀ ℤ :=
  Finsupp.ofSupportFinite
    (fun P => match P with
      | Sum.inl P => (differentExponent F K P : ℤ)
      | Sum.inr _ => 0)
    (by
      have hfin : {Q : FinitePlace F K | differentExponent F K Q ≠ 0}.Finite := by
        refine Set.Finite.subset (Ideal.finite_factors (differentIdeal_ne_bot' F K)) ?_
        intro Q hQ
        exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hQ)
      refine Set.Finite.subset (Set.Finite.image Sum.inl hfin) ?_
      intro P hP
      rcases P with Q | Q
      · refine Set.mem_image_of_mem Sum.inl ?_
        simpa [Function.support] using hP
      · simp at hP)

@[simp]
theorem differentDivisor_inl (P : FinitePlace F K) :
    differentDivisor F K (Sum.inl P) = (differentExponent F K P : ℤ) :=
  congrFun Finsupp.ofSupportFinite_coe (Sum.inl P)

@[simp]
theorem differentDivisor_inr (P : InfinityPlace F K) :
    differentDivisor F K (Sum.inr P) = 0 :=
  congrFun Finsupp.ofSupportFinite_coe (Sum.inr P)

end

end FormalDerivative
