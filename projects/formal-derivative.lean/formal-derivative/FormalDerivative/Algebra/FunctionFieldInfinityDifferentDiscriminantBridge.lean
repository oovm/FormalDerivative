import FormalDerivative.Algebra.FunctionFieldInfinityDiscriminant
import FormalDerivative.Algebra.FunctionFieldDifferentDiscriminantBridge
import FormalDerivative.Algebra.FunctionFieldInfinityMonogenicLocal
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# 倒数图：判别式与分歧理想之桥（T33）

把 `FunctionFieldDifferentDiscriminantBridge.lean`（有限图 `F[X]` 的
「判别式–分歧理想桥」）整体镜像到倒数图 `F[Y]`（`Y = X⁻¹`）：

* `A = ↥(infinityPolynomials F K)`（`≅ F[Y]`），
* `k = ↥(infinityChartField F K)`（`= F(Y)`），
* `B = InfinityIntegers F K`（`A` 在 `K` 中的整闭包）。

设 `b : Basis ι A B` 是整基，`infinityDiscA F K ι b ∈ F[Y]` 是整基判别式
（`FunctionFieldInfinityDiscriminant.lean`），
`𝔇_∞ = differentIdeal F[Y] B` 是无穷远分歧理想
（`FunctionFieldInfinityMonogenicLocal.lean`）。

本文件给出无穷远版本的四个结论：

* `infinityDifferentIdeal_ne_bot'`：可分扩张的无穷远分歧理想非零。
* `infinityDiscA_mem_infinityDifferentIdeal`：`algebraMap infinityDiscA ∈ 𝔇_∞`。
* `infinityDifferentExponent_le_multiplicity_span_infinityDiscA`：对每个无穷远位置 `Q`，
  `v_Q(𝔇_∞) ≤ v_Q((infinityDiscA))`。
* `multiplicity_span_infinityDiscA_eq_ramificationIndex_mul`：主理想扩张的重数公式
  `v_Q((infinityDiscA)·B) = e_Q · v_q((infinityDiscA))`，其中 `q = Q ∩ F[Y]`。
* `infinityDifferentExponent_le_ramificationIndex_mul_multiplicity`：组合成
  `v_Q(𝔇_∞) ≤ e_Q · v_q((infinityDiscA))`。

证明思路与有限图版本一一对应，唯一的差异是倒数图的隐性代数实例与
`infinityChart_tower` 只在默认透明度下 defeq，故开启
`backward.isDefEq.respectTransparency false`，并在需要处按
`FunctionFieldInfinityDiscriminant.lean` / `FunctionFieldInfinityKaehlerTrace.lean`
的显式钉法（`@Submodule.traceDual`、`@IsScalarTower.algebraMap_apply`、`infinityChart_tower`）传入实例。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
-- 倒数图的隐性代数实例与 `infinityChart_tower` 只在默认透明度下 defeq。
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

section InfinityBridge

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))

/-- **无穷远分歧理想非零**。

`K / F(Y)` 有限可分，`InfinityIntegers` 是 `F[Y]` 在 `K` 中的整闭包，
由 Mathlib 的 `differentIdeal_ne_bot` 得 `𝔇_∞ ≠ ⊥`。 -/
theorem infinityDifferentIdeal_ne_bot' :
    differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) ≠ ⊥ :=
  differentIdeal_ne_bot (A := ↥(infinityPolynomials F K)) (B := InfinityIntegers F K)

/-- **判别式落在无穷远分歧理想中**。

`algebraMap infinityDiscA`（判别式作为 `B = InfinityIntegers F K` 的元素）属于 `𝔇_∞`。

证明先把成员关系化归为分式理想成员关系
`algebraMap infinityDiscA ∈ (𝔇_∞ : FractionalIdeal B⁰ K)`：用 `coeIdeal_differentIdeal`
把 `𝔇_∞` 写成 `(dual 1)⁻¹`，再用 `mem_inv_iff` 把目标化为
「对任意 `y ∈ dual 1`，`algebraMap infinityDiscA · y ∈ (1 : FractionalIdeal B⁰ K)`」。
由 `coeToSubmodule_dual_one`，`y` 是迹对偶元素，故 `infinityDisc_mul_traceDual_le`
给出 `y' : B` 使 `(y' : K) = algebraMap infinityDiscA • y`，这正是 `(1)` 的成员关系。
最后用 `mem_coeIdeal` 回到理想成员关系，并由 `algebraMap B K` 的单射得
`y = algebraMap infinityDiscA`。 -/
theorem infinityDiscA_mem_infinityDifferentIdeal :
    algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (infinityDiscA F K ι b) ∈
      differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) := by
  -- 第一步：证明分式理想形式的成员关系
  have hfrac : algebraMap ↥(infinityPolynomials F K) K (infinityDiscA F K ι b) ∈
      (differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) :
        FractionalIdeal (InfinityIntegers F K)⁰ K) := by
    rw [coeIdeal_differentIdeal ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
      (InfinityIntegers F K)]
    rw [FractionalIdeal.mem_inv_iff
      (FractionalIdeal.dual_ne_zero ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (one_ne_zero))]
    intro y hy
    -- `y` 是迹对偶 `1ᵛ` 的元素（`traceDual` 的实例按 `infinityChart_tower` 显式钉住）
    have hy' : y ∈ (@Submodule.traceDual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
        (InfinityIntegers F K)
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (infinityChart_tower F K) inferInstance
        (1 : Submodule (InfinityIntegers F K) K)) := by
      rw [← FractionalIdeal.coeToSubmodule_dual_one ↥(infinityPolynomials F K)
        ↥(infinityChartField F K) K (InfinityIntegers F K)]
      exact FractionalIdeal.mem_coeToSubmodule.mpr hy
    obtain ⟨y', hy''⟩ := infinityDisc_mul_traceDual_le F K ι b hy'
    refine (FractionalIdeal.mem_one_iff (nonZeroDivisors (InfinityIntegers F K))).mpr ⟨y', ?_⟩
    change ((y' : InfinityIntegers F K) : K) =
      algebraMap ↥(infinityPolynomials F K) K (infinityDiscA F K ι b) * y
    rw [hy'', Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) ↥(infinityChartField F K) K]
  -- 第二步：回到理想成员关系，并用 `algebraMap B K` 的单射把代表元换成 `algebraMap discA`
  rw [FractionalIdeal.mem_coeIdeal (nonZeroDivisors (InfinityIntegers F K))] at hfrac
  obtain ⟨y, hyD, hyeq⟩ := hfrac
  have hy : y = algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
      (infinityDiscA F K ι b) := by
    apply IsFractionRing.injective (InfinityIntegers F K) K
    rw [hyeq, IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K]
  rwa [hy] at hyD

/-- **局部重数不等式**。

对每个无穷远位置 `Q`，分歧理想中 `Q` 的重数不超过主理想 `(algebraMap infinityDiscA)`
中 `Q` 的重数，即 `v_Q(𝔇_∞) ≤ v_Q((infinityDiscA))`。

由 A 得 `(algebraMap infinityDiscA) ≤ 𝔇_∞`，再对
`IsDedekindDomain.HeightOneSpectrum.multiplicity_le_of_ideal_ge` 使用
`I = 𝔇_∞`、`J = (algebraMap infinityDiscA)`；`J ≠ ⊥` 由 `algebraMap` 单射与
`infinityDiscA ≠ 0` 得到。 -/
theorem infinityDifferentExponent_le_multiplicity_span_infinityDiscA (Q : InfinityPlace F K) :
    infinityDifferentExponent F K Q ≤
      multiplicity Q.asIdeal
        (Ideal.span {(algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityDiscA F K ι b) : InfinityIntegers F K)}) := by
  have hle : Ideal.span {(algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (infinityDiscA F K ι b) : InfinityIntegers F K)} ≤
      differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact infinityDiscA_mem_infinityDifferentIdeal F K ι b
  have hJ : Ideal.span {(algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (infinityDiscA F K ι b) : InfinityIntegers F K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    apply infinityDiscA_ne_zero F K ι b
    exact FaithfulSMul.algebraMap_injective ↥(infinityPolynomials F K) (InfinityIntegers F K)
      (by simpa using h)
  exact Q.multiplicity_le_of_ideal_ge hle hJ

/-- 无穷远位置 `Q` 对 `F[Y]` 的分裂重数。 -/
noncomputable def infinityRamificationIndex (Q : InfinityPlace F K) : ℕ :=
  multiplicity Q.asIdeal
    (Ideal.map (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K))
      (Q.asIdeal.comap (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K))))

/-- **主理想扩张的重数公式**。

记 `q = Q.asIdeal.comap (algebraMap F[Y] B)`（`Q` 在 `F[Y]` 下方的素理想），
则主理想 `(algebraMap infinityDiscA) = (infinityDiscA).map (algebraMap F[Y] B)` 中 `Q` 的重数满足
`v_Q((infinityDiscA)·B) = e_Q · v_q((infinityDiscA))`，其中 `e_Q = infinityRamificationIndex F K Q`。

证明用 `Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul`
（取 `R = F[Y]`、`S = B`、`I = (infinityDiscA)`、`q = Q ∩ F[Y]`、`w = Q.asIdeal`），
再把 `emultiplicity` 换成 `multiplicity`，并用
`Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity` 把 `ramificationIdx'`
与项目定义 `infinityRamificationIndex` 对齐。 -/
theorem multiplicity_span_infinityDiscA_eq_ramificationIndex_mul (Q : InfinityPlace F K) :
    multiplicity Q.asIdeal
        (Ideal.span {(algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
          (infinityDiscA F K ι b) : InfinityIntegers F K)}) =
      infinityRamificationIndex F K Q *
        multiplicity
          (Q.asIdeal.comap (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)))
          (Ideal.span {infinityDiscA F K ι b}) := by
  classical
  -- `q`：`Q` 在 `F[Y]` 下方的素理想；`I`：判别式主理想
  let q : Ideal ↥(infinityPolynomials F K) :=
    Q.asIdeal.comap (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K))
  let I : Ideal ↥(infinityPolynomials F K) := Ideal.span {infinityDiscA F K ι b}
  have hq_prime : q.IsPrime :=
    Q.isPrime.comap (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K))
  -- `q ≠ ⊥`：整数环中的非零元给出 `q` 的非零元
  have hq_ne_bot : q ≠ ⊥ := by
    obtain ⟨x, hxQ, hx0⟩ : ∃ x, x ∈ Q.asIdeal ∧ x ≠ 0 := by
      by_contra! h
      apply Q.ne_bot
      rw [Submodule.eq_bot_iff]
      intro y hy
      exact h y hy
    have hint : IsIntegral ↥(infinityPolynomials F K) x :=
      IsIntegralClosure.isIntegral ↥(infinityPolynomials F K) K x
    exact Ideal.under_ne_bot_of_integral_mem hx0 hxQ hint
  have hq_map : q.map (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hq_ne_bot
  have hI : I ≠ ⊥ := by
    show Ideal.span {infinityDiscA F K ι b} ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact infinityDiscA_ne_zero F K ι b
  -- `(algebraMap infinityDiscA) = I.map (algebraMap F[Y] B)`
  have hspan : Ideal.span {(algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (infinityDiscA F K ι b) : InfinityIntegers F K)} =
      I.map (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)) := by
    show Ideal.span {(algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (infinityDiscA F K ι b) : InfinityIntegers F K)} =
      Ideal.map (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K))
        (Ideal.span {infinityDiscA F K ι b})
    rw [Ideal.map_span, Set.image_singleton]
  rw [hspan]
  -- `infinityRamificationIndex` 与 `ramificationIdx'` 一致
  have hram : infinityRamificationIndex F K Q = q.ramificationIdx' Q.asIdeal :=
    (Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hq_map Q.isPrime).symm
  -- 把 `multiplicity` 的目标转为 `emultiplicity`
  refine multiplicity_eq_of_emultiplicity_eq_some ?_
  rw [hram]
  -- 主理想扩张的重数乘性
  rw [Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (v := q) (w := Q.asIdeal) (I := I) hI
    (Ideal.prime_of_isPrime hq_ne_bot hq_prime).irreducible Q.irreducible Q.ne_bot]
  rw [FiniteMultiplicity.emultiplicity_eq_multiplicity
    (FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hq_ne_bot hq_prime) hI), Nat.cast_mul]

/-- **给每位置处的局部上界**。

组合 B 与 C，得到 `v_Q(𝔇_∞) ≤ e_Q · v_q((infinityDiscA))`。 -/
theorem infinityDifferentExponent_le_ramificationIndex_mul_multiplicity
    (Q : InfinityPlace F K) :
    infinityDifferentExponent F K Q ≤
      infinityRamificationIndex F K Q *
        multiplicity
          (Q.asIdeal.comap (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)))
          (Ideal.span {infinityDiscA F K ι b}) := by
  rw [← multiplicity_span_infinityDiscA_eq_ramificationIndex_mul F K ι b Q]
  exact infinityDifferentExponent_le_multiplicity_span_infinityDiscA F K ι b Q

end InfinityBridge

end

end FormalDerivative
