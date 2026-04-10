import FormalDerivative.Algebra.FunctionFieldDiscriminant
import FormalDerivative.Algebra.FunctionFieldDifferentDivisor
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# 判别式与分歧理想之桥（函数域 abc 的 `hdeg` 缺口 · 第一座桥）

设 `A = F[X]`、`B = ringOfIntegers F K`（`K` 中的整闭包），`b : Basis ι A B` 是整基，
`discA F K ι b ∈ F[X]` 是整基判别式（`FunctionFieldDiscriminant.lean`），
`𝔇 = differentIdeal F[X] B` 是分歧理想（`FunctionFieldDifferentDivisor.lean`）。

本文件把「判别式」与「分歧理想」接起来，给出 Mason–Stothers 型 `hdeg` 缺口所需的
局部形式：

* `discA_mem_differentIdeal`：`algebraMap discA ∈ 𝔇`。
  即判别式（作为 `B` 的元素）落在分歧理想中。
* `differentExponent_le_multiplicity_span_discA`：对每个有限位置 `P`，
  `v_P(𝔇) ≤ v_P((discA))`，其中 `(discA) = Ideal.span {algebraMap discA}`。
* `multiplicity_span_discA_eq_ramificationIndex_mul`：主理想扩张的重数公式
  `v_P((discA)·B) = e_P · v_p((discA))`，其中 `p = P ∩ F[X]`。
* `differentExponent_le_ramificationIndex_mul_multiplicity_discA`：把前两条组合成
  `v_P(𝔇) ≤ e_P · v_p((discA))`。

证明思路：

`discA_mem_differentIdeal` 的核心是 `disc_mul_traceDual_le`（判别式把迹对偶
`1ᵛ = 𝔇⁻¹` 映入 `B`）。先把它翻译成分式理想形式的成员关系
`algebraMap discA ∈ (𝔇 : FractionalIdeal B⁰ K)`：由 `coeIdeal_differentIdeal`
把 `𝔇` 写成 `(dual 1)⁻¹`，再用 `FractionalIdeal.mem_inv_iff` 把成员关系化归为
「对每个 `y ∈ dual 1`，`algebraMap discA · y ∈ 1`」，其中 `dual 1` 通过
`FractionalIdeal.coeToSubmodule_dual_one` 等同于迹对偶 `1ᵛ`。最后用
`FractionalIdeal.mem_coeIdeal` 把分式理想成员关系展开回理想成员关系，
并利用 `algebraMap B K` 的单射消去。

重数公式用 Mathlib 的 `Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul`：
对 `I = (discA) ⊆ F[X]`，`w = P.asIdeal`，`v = p = P.asIdeal.comap (algebraMap F[X] B)`，
有 `emultiplicity w (I.map (algebraMap F[X] B)) = ramificationIdx' v w * emultiplicity v I`；
再用 `emultiplicity ↔ multiplicity` 与 `ramificationIdx'` 同项目 `ramificationIndex`
的一致性得到最终等式。
-/

namespace FormalDerivative

noncomputable section

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

section Bridge

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι F[X] (ringOfIntegers F K))

/-- **目标 A：判别式落在分歧理想中**。

`algebraMap discA`（判别式作为 `B = ringOfIntegers F K` 的元素）属于分歧理想 `𝔇`。

证明先把成员关系化归为分式理想成员关系
`algebraMap discA ∈ (𝔇 : FractionalIdeal B⁰ K)`：用 `coeIdeal_differentIdeal`
把 `𝔇` 写成 `(dual 1)⁻¹`，再用 `mem_inv_iff` 把目标化为
「对任意 `y ∈ dual 1`，`algebraMap discA · y ∈ (1 : FractionalIdeal B⁰ K)`」。
由 `coeToSubmodule_dual_one`，`y` 是迹对偶元素，故 `disc_mul_traceDual_le` 给出
`y' : B` 使 `(y' : K) = algebraMap discA • y`，这正是 `(1)` 的成员关系。
最后用 `mem_coeIdeal` 回到理想成员关系，并由 `algebraMap B K` 的单射得
`y = algebraMap discA`。 -/
theorem discA_mem_differentIdeal :
    algebraMap F[X] (ringOfIntegers F K) (discA F K ι b) ∈
      differentIdeal F[X] (ringOfIntegers F K) := by
  -- 第一步：证明分式理想形式的成员关系
  have hfrac : algebraMap F[X] K (discA F K ι b) ∈
      (differentIdeal F[X] (ringOfIntegers F K) :
        FractionalIdeal (ringOfIntegers F K)⁰ K) := by
    rw [coeIdeal_differentIdeal F[X] F⟮X⟯ K (ringOfIntegers F K)]
    rw [FractionalIdeal.mem_inv_iff
      (FractionalIdeal.dual_ne_zero F[X] F⟮X⟯ (one_ne_zero))]
    intro y hy
    -- `y` 是迹对偶 `1ᵛ` 的元素
    have hy' : y ∈ Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K) := by
      rw [← FractionalIdeal.coeToSubmodule_dual_one F[X] F⟮X⟯ K (ringOfIntegers F K)]
      exact FractionalIdeal.mem_coeToSubmodule.mpr hy
    obtain ⟨y', hy''⟩ := disc_mul_traceDual_le F K ι b hy'
    refine (FractionalIdeal.mem_one_iff (nonZeroDivisors (ringOfIntegers F K))).mpr ⟨y', ?_⟩
    change ((y' : ringOfIntegers F K) : K) = algebraMap F[X] K (discA F K ι b) * y
    rw [hy'', Algebra.smul_def, ← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]
  -- 第二步：回到理想成员关系，并用 `algebraMap B K` 的单射把代表元换成 `algebraMap discA`
  rw [FractionalIdeal.mem_coeIdeal (nonZeroDivisors (ringOfIntegers F K))] at hfrac
  obtain ⟨y, hyD, hyeq⟩ := hfrac
  have hy : y = algebraMap F[X] (ringOfIntegers F K) (discA F K ι b) := by
    apply IsFractionRing.injective (ringOfIntegers F K) K
    rw [hyeq, IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
  rwa [hy] at hyD

/-- **目标 B：局部重数不等式**。

对每个有限位置 `P`，分歧理想中 `P` 的重数不超过主理想 `(algebraMap discA)` 中 `P` 的重数，
即 `v_P(𝔇) ≤ v_P((discA))`。

由 A 得 `(algebraMap discA) ≤ 𝔇`，再对
`IsDedekindDomain.HeightOneSpectrum.multiplicity_le_of_ideal_ge` 使用
`I = 𝔇`、`J = (algebraMap discA)`；`J ≠ ⊥` 由 `algebraMap` 单射与 `discA ≠ 0` 得到。 -/
theorem differentExponent_le_multiplicity_span_discA (P : FinitePlace F K) :
    differentExponent F K P ≤
      multiplicity P.asIdeal
        (Ideal.span {(algebraMap F[X] (ringOfIntegers F K) (discA F K ι b) : ringOfIntegers F K)}) := by
  have hle : Ideal.span {(algebraMap F[X] (ringOfIntegers F K) (discA F K ι b) : ringOfIntegers F K)} ≤
      differentIdeal F[X] (ringOfIntegers F K) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact discA_mem_differentIdeal F K ι b
  have hJ : Ideal.span {(algebraMap F[X] (ringOfIntegers F K) (discA F K ι b) : ringOfIntegers F K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    apply discA_ne_zero F K ι b
    apply ringOfIntegers.algebraMap_injective F K
    simpa using h
  exact P.multiplicity_le_of_ideal_ge hle hJ

/-- **目标 C：主理想扩张的重数公式**。

记 `p = P.asIdeal.comap (algebraMap F[X] B)`（`P` 在 `F[X]` 下方的素理想），
则主理想 `(algebraMap discA) = (discA).map (algebraMap F[X] B)` 中 `P` 的重数满足
`v_P((discA)·B) = e_P · v_p((discA))`，其中 `e_P = ramificationIndex F K P`。

证明用 `Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul`
（取 `R = F[X]`、`S = B`、`I = (discA)`、`v = p`、`w = P.asIdeal`），
再把 `emultiplicity` 换成 `multiplicity`，并用
`Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity` 把 `ramificationIdx'` 与项目定义
`ramificationIndex` 对齐。 -/
theorem multiplicity_span_discA_eq_ramificationIndex_mul (P : FinitePlace F K) :
    multiplicity P.asIdeal
        (Ideal.span {(algebraMap F[X] (ringOfIntegers F K) (discA F K ι b) : ringOfIntegers F K)}) =
      ramificationIndex F K P *
        multiplicity (P.asIdeal.comap (algebraMap F[X] (ringOfIntegers F K)))
          (Ideal.span {discA F K ι b}) := by
  classical
  -- `p`：`P` 在 `F[X]` 下方的素理想；`I`：判别式主理想
  let p : Ideal F[X] := P.asIdeal.comap (algebraMap F[X] (ringOfIntegers F K))
  let I : Ideal F[X] := Ideal.span {discA F K ι b}
  have hp_prime : p.IsPrime := P.isPrime.comap (algebraMap F[X] (ringOfIntegers F K))
  -- `p ≠ ⊥`：整数环中的非零元给出 `p` 的非零元
  have hp_ne_bot : p ≠ ⊥ := by
    obtain ⟨x, hxP, hx0⟩ : ∃ x, x ∈ P.asIdeal ∧ x ≠ 0 := by
      by_contra! h
      apply P.ne_bot
      rw [Submodule.eq_bot_iff]
      intro y hy
      exact h y hy
    have hint : IsIntegral F[X] x := IsIntegralClosure.isIntegral F[X] K x
    exact Ideal.under_ne_bot_of_integral_mem hx0 hxP hint
  have hp_map : p.map (algebraMap F[X] (ringOfIntegers F K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hp_ne_bot
  have hI : I ≠ ⊥ := by
    show Ideal.span {discA F K ι b} ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact discA_ne_zero F K ι b
  -- `(algebraMap discA) = I.map (algebraMap F[X] B)`
  have hspan : Ideal.span {(algebraMap F[X] (ringOfIntegers F K) (discA F K ι b) : ringOfIntegers F K)} =
      I.map (algebraMap F[X] (ringOfIntegers F K)) := by
    show Ideal.span {(algebraMap F[X] (ringOfIntegers F K) (discA F K ι b) : ringOfIntegers F K)} =
      Ideal.map (algebraMap F[X] (ringOfIntegers F K)) (Ideal.span {discA F K ι b})
    rw [Ideal.map_span, Set.image_singleton]
  rw [hspan]
  -- `ramificationIndex` 与 `ramificationIdx'` 一致
  have hram : ramificationIndex F K P = p.ramificationIdx' P.asIdeal :=
    (Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hp_map P.isPrime).symm
  -- 把 `multiplicity` 的目标转为 `emultiplicity`
  refine multiplicity_eq_of_emultiplicity_eq_some ?_
  rw [hram]
  -- 主理想扩张的重数乘性
  rw [Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (v := p) (w := P.asIdeal) (I := I) hI
    (Ideal.prime_of_isPrime hp_ne_bot hp_prime).irreducible P.irreducible P.ne_bot]
  rw [FiniteMultiplicity.emultiplicity_eq_multiplicity
    (FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hp_ne_bot hp_prime) hI), Nat.cast_mul]

/-- **目标 D：给每位置处的局部上界**。

组合 B 与 C，得到 `v_P(𝔇) ≤ e_P · v_p((discA))`。 -/
theorem differentExponent_le_ramificationIndex_mul_multiplicity_discA (P : FinitePlace F K) :
    differentExponent F K P ≤
      ramificationIndex F K P *
        multiplicity (P.asIdeal.comap (algebraMap F[X] (ringOfIntegers F K)))
          (Ideal.span {discA F K ι b}) := by
  rw [← multiplicity_span_discA_eq_ramificationIndex_mul F K ι b P]
  exact differentExponent_le_multiplicity_span_discA F K ι b P

end Bridge

end

end FormalDerivative
