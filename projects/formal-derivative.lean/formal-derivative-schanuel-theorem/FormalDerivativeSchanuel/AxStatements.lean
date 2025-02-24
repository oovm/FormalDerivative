import FormalDerivativeSchanuel.AxN1Algebraic
import FormalDerivativeSchanuel.AxN2Rank
import FormalDerivativeSchanuel.AxModel
import FormalDerivativeSchanuel.AxLogIndependence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# 两个顶层命题的冻结陈述

本文件把研究目标固定成两个可逐字对照的 `Prop`，内部模型（配对类、关系格、留数、
微分形式、检测行）不再改写它们。

## 1. 经典 Schanuel 猜想

对照 Formal Conjectures 的 `Schanuel.schanuel_conjecture`（提交
`6fbb54f24ccc2e64dcfaffc28c58950e377110d2`）：对任意 `n` 与 `z : Fin n → ℂ`，
若 `z` 在 `ℚ` 上线性独立，则

`ℚ(z₁,…,zₙ, exp z₁,…,exp zₙ)` 在 `ℚ` 上的超越次数至少为 `n`。

指数取 `Complex.exp`，结论取指定坐标生成子域的超越次数，而不是整个 `ℂ` 的。

## 2. 单导子、特征零的 Ax–Schanuel 定理

设 `K` 是特征零微分域，`D` 是导子，`C = ker D`。对 `n ≥ 1`、`x : Fin n → K`、
`y : Fin n → Kˣ`，若 `D yᵢ = yᵢ D xᵢ` 且 `x` 模常数域在 `ℚ` 上线性独立：

`∀ q : Fin n → ℚ, ∑ qᵢxᵢ ∈ C → q = 0`，

则 `trdeg_C C(x₁,…,xₙ,y₁,…,yₙ) ≥ n + 1`。

## 3. 与现有结果的接线

`axSchanuelSingle_fin_one` 用 [AxN1Algebraic.algebraicIndependent_pair](./AxN1Algebraic.lean)
签收 `n = 1` 情形：模常数有理独立在该情形等价于 `D x ≠ 0`，代数独立给出
`C(x,y)` 的超越次数为 `2`。

`n ≥ 2` 的完整命题已在 [AxTrdeg.axSchanuelSingle](./AxTrdeg.lean) 无条件签收。
路线不再依赖 `finrank Ω = trdeg`：

1. [AxTrdeg.rank_kaehler_le_mk_of_isTranscendenceBasis](./AxTrdeg.lean)：
   任取超越基 `B`，`Ω(E⁄C)` 被 `{dt : t ∈ B}` 张成，故 `rank Ω ≤ #B = trdeg_C E`；
   证明用导子在可分代数扩张上消失，不调用 Kähler–超越次数等式。
2. [AxTrdeg.coordPairingForm_option_linearIndependent](./AxTrdeg.lean)：
   `n` 个配对形式与一个非零 `dxᵢ` 联合 `E`-线性无关。
3. `LinearIndependent.cardinal_le_rank` 与 `rank_span_le` 给出
   `n + 1 ≤ rank Ω ≤ trdeg_C C(x,y)`。

`axSchanuelSingle_of_differentialDim` 保留为使用 `finrank` 的另一条条件性路径，
它不再是相对顶层命题的缺口。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

noncomputable section

namespace FormalDerivativeSchanuel

open FormalDerivative

universe u

/-- 经典 Schanuel 猜想：`ℚ` 上线性独立的复数及其指数生成子域的超越次数下界。 -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ),
    LinearIndependent ℚ z →
      (n : Cardinal) ≤ Algebra.trdeg ℚ
        ↥(IntermediateField.adjoin ℚ
          (Set.range z ∪ Set.range fun i => Complex.exp (z i)))

/-- 单导子、特征零的 Ax–Schanuel 定理。 -/
def AxSchanuelSingle : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
    (n : ℕ) (hn : 1 ≤ n) (x : Fin n → K) (y : Fin n → Kˣ),
    (∀ i, D (y i : K) = (y i : K) * D (x i)) →
    (∀ q : Fin n → ℚ, (∑ i, q i • x i) ∈ constantSubfield D hD → q = 0) →
    (n + 1 : Cardinal) ≤ Algebra.trdeg ↥(constantSubfield D hD)
      ↥(IntermediateField.adjoin ↥(constantSubfield D hD)
        (Set.range x ∪ Set.range fun i => (y i : K)))

/-! ## 标准前提的两个推论 -/

/-- 模常数有理独立推出某个 `D xᵢ ≠ 0`（非空指标集）。 -/
theorem exists_deriv_ne_zero_of_modConstant
    {K : Type*} [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → K)
    (hmod : ∀ q : ι → ℚ, (∑ i, q i • x i) ∈ constantSubfield D hD → q = 0) :
    ∃ i, D (x i) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hmem : x j ∈ constantSubfield D hD := mem_constantSubfield.mpr (h j)
  have hq := hmod (Pi.single j (1 : ℚ) : ι → ℚ) ?_
  · have h1 : (Pi.single j (1 : ℚ) : ι → ℚ) j = 1 := by simp
    rw [hq] at h1
    simp at h1
  · simpa [Pi.single_apply] using hmem

/-- 标准前提推出乘法独立：`∏ yᵢ^{bᵢ} ∈ C` 迫使 `b = 0`。 -/
theorem multiplicative_independent_of_modConstant
    {K : Type*} [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
    {ι : Type*} [Fintype ι] (x : ι → K) (y : ι → Kˣ)
    (hdy : ∀ i, D (y i : K) = (y i : K) * D (x i))
    (hmod : ∀ q : ι → ℚ, (∑ i, q i • x i) ∈ constantSubfield D hD → q = 0) :
    ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ constantSubfield D hD → b = 0 := by
  classical
  intro b hb
  have hpair : ∀ i, D (x i) = unitLogDeriv D (y i) := by
    intro i
    rw [AxN2Rank.unitLogDeriv_eq_div]
    have hy : (y i : K) ≠ 0 := (y i).ne_zero
    rw [hdy i]
    field_simp
  have hy : ∀ i, y i ∈ realizableUnits D hD := fun i =>
    mem_realizableUnits.mpr ⟨x i, hpair i⟩
  have hbK : ((∏ i, y i ^ b i : Kˣ) : K) ∈ constantSubfield D hD := by
    rw [AxModel.prod_val_eq]
    exact hb
  have hprod : (((∏ i, y i ^ b i : Kˣ) : K) ∈ constantSubgroup D hD) :=
    mem_constantSubgroup.mpr (mem_constantSubfield.mp hbK)
  have hsum : (∑ i, b i • x i) ∈ constantSubgroup D hD :=
    (relation_iff_of_units D hD x y hy hpair b).mpr hprod
  have hsumC : (∑ i, b i • x i) ∈ constantSubfield D hD :=
    mem_constantSubfield.mpr (mem_constantSubgroup.mp hsum)
  have hsumQ : (∑ i, (b i : ℚ) • x i) ∈ constantSubfield D hD := by
    have hEq : (∑ i, (b i : ℚ) • x i) = ∑ i, b i • x i :=
      Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℚ (b i) (x i)
    rw [hEq]
    exact hsumC
  have hq := hmod (fun i => (b i : ℚ)) hsumQ
  funext i
  apply Int.cast_injective (α := ℚ)
  simpa using congrFun hq i

/-! ## `n = 1`：顶层命题的真实实例 -/

/-- **`n = 1` 的 Ax–Schanuel**：由单对代数独立定理签收。 -/
theorem axSchanuelSingle_fin_one
    {K : Type u} [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
    (x : Fin 1 → K) (y : Fin 1 → Kˣ)
    (hdy : ∀ i, D (y i : K) = (y i : K) * D (x i))
    (hmod : ∀ q : Fin 1 → ℚ, (∑ i, q i • x i) ∈ constantSubfield D hD → q = 0) :
    (2 : Cardinal) ≤ Algebra.trdeg ↥(constantSubfield D hD)
      ↥(IntermediateField.adjoin ↥(constantSubfield D hD)
        (Set.range x ∪ Set.range fun i => (y i : K))) := by
  classical
  let Ck := constantSubfield D hD
  let E : IntermediateField Ck K :=
    IntermediateField.adjoin Ck (Set.range x ∪ Set.range fun i => (y i : K))
  have hx : D (x 0) ≠ 0 := by
    intro hzero
    have hmem : x 0 ∈ Ck := mem_constantSubfield.mpr hzero
    have hq := hmod (fun _ => 1) ?_
    · exact one_ne_zero (congrFun hq 0)
    · have hsum : (∑ i : Fin 1, (fun _ => (1 : ℚ)) i • x i) = x 0 := by simp
      rw [hsum]
      exact hmem
  have hpair : D (x 0) = D (y 0 : K) / (y 0 : K) := by
    have hy : (y 0 : K) ≠ 0 := (y 0).ne_zero
    rw [hdy 0]
    field_simp
  have hAI : AlgebraicIndependent Ck ![x 0, (y 0 : K)] :=
    AxN1Algebraic.algebraicIndependent_pair D hD (y 0).ne_zero hpair hx
  have hmemE : ∀ i : Fin 2, ![x 0, (y 0 : K)] i ∈ E := by
    intro i
    fin_cases i
    · exact IntermediateField.subset_adjoin Ck _ (Or.inl ⟨0, rfl⟩)
    · exact IntermediateField.subset_adjoin Ck _ (Or.inr ⟨0, rfl⟩)
  let z : Fin 2 → E := fun i => ⟨![x 0, (y 0 : K)] i, hmemE i⟩
  have hE : AlgebraicIndependent Ck z := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq
      (x := z) (f := RingHom.id Ck) (g := algebraMap E K) ?_ (fun _ _ h => h) ?_
    · simpa [z, Function.comp_def] using hAI
    · ext c
      simp
  let zU : ULift.{u} (Fin 2) → E := fun i => z i.down
  have hEU : AlgebraicIndependent Ck zU :=
    hE.comp ULift.down ULift.down_injective
  have hle := hEU.cardinalMk_le_trdeg
  simpa [zU, z, E] using hle

/-- **顶层命题的条件化归约**：在“坐标域 Kähler 模有限”与“微分维数等于超越次数”
两条推论成立时，标准前提直接给出完整 Ax–Schanuel。

这是使用 `finrank` 的条件性路径；无条件证明见
[AxTrdeg.axSchanuelSingle](./AxTrdeg.lean)，它不以这两条为假设。 -/
theorem axSchanuelSingle_of_differentialDim
    (hfin : ∀ (K : Type u) [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
      (n : ℕ) (x : Fin n → K) (y : Fin n → Kˣ),
      Module.Finite ↥(AxModel.coordField D hD x y)
        (KaehlerDifferential ↥(constantSubfield D hD)
          ↥(AxModel.coordField D hD x y)))
    (htrdeg : ∀ (K : Type u) [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
      (n : ℕ) (x : Fin n → K) (y : Fin n → Kˣ),
      (Module.finrank ↥(AxModel.coordField D hD x y)
        (KaehlerDifferential ↥(constantSubfield D hD)
          ↥(AxModel.coordField D hD x y)) : Cardinal)
        = Algebra.trdeg ↥(constantSubfield D hD) ↥(AxModel.coordField D hD x y)) :
    AxSchanuelSingle.{u} := by
  intro K _ _ D hD n hn x y hdy hmod
  have hind := multiplicative_independent_of_modConstant D hD x y hdy hmod
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hDx := exists_deriv_ne_zero_of_modConstant D hD x hmod
  have hpair : ∀ i, D (x i) = D (y i : K) / (y i : K) := by
    intro i
    have hy : (y i : K) ≠ 0 := (y i).ne_zero
    rw [hdy i]
    field_simp
  haveI := hfin K D hD n x y
  have hdim := AxLogIndependence.finrank_coordKaehler_ge_card_add_one
    D hD x y hind hpair hDx
  have hdimC : (n + 1 : Cardinal) ≤
      (Module.finrank ↥(AxModel.coordField D hD x y)
        (KaehlerDifferential ↥(constantSubfield D hD)
          ↥(AxModel.coordField D hD x y)) : Cardinal) := by
    simpa [Fintype.card_fin] using hdim
  rw [htrdeg K D hD n x y] at hdimC
  exact hdimC

end FormalDerivativeSchanuel
