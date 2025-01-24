import FormalDerivativeSchanuel.AxModelRow
import FormalDerivativeSchanuel.AxDiffStructure
import FormalDerivativeSchanuel.AxResidueOrder
import FormalDerivativeSchanuel.AxTraceNorm
import FormalDerivativeSchanuel.AxN2Forms
import FormalDerivativeSchanuel.DerivationExtension
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Kaehler.Basic

/-!
# 同一行：常系数关系的消去

本文件把 [AxResidueOrder.euler_local_lemma](./AxResidueOrder.lean) 接到
[AxModelRow](./AxModelRow.lean) 的模型上，闭合 §7 的验收出口：

对每个 `a ≠ 0`，由原题数据构造同一个整数行 `r`，使

* `r · a = [E : F] ≠ 0`（检测，来自 `AxModelRow.exists_modelRow_detects`）；
* 对每条坐标域上的常系数微分关系 `∑ cᵢ ωᵢ = 0`（`cᵢ ∈ C`，`ωᵢ = dlog yᵢ - dxᵢ ∈ Ω(E⁄C)`），
  有 `r · c = 0`。

证明路线：

1. 把 `d/dT` 经 `e : k(T) ≃ F` 搬到 `F`，得到 `Differential F`；
2. 有限维扩张给出 `Differential E`（`diffPair` 同时取出相容性），并在
   `AlgebraicClosure E` 中取正规闭包 `N`，得到 `IsGalois F N` 与全套
   `DifferentialAlgebra` 实例；
3. 常系数关系是 `Ω(K⁄C)` 中的关系，先由 [coord_relation_of_K_relation](./AxRowRelation.lean)
   降到 `Ω(E⁄C)`（对每条关系取坐标域上使求值非零的导子，用
   [DerivationExtension.exists_derivation_extension](./DerivationExtension.lean)
   延拓到 `K`，在 `Ω(K⁄C)` 中求值后沿 `E → K` 的单射下降），再用模型导子求值；
4. 迹与范数把它压到 `F`：`Tr(∂z) = ∂Tr(z)`、`Tr(∂z/z) = ∂Nz/Nz`；
5. 经 `e` 回到 `k(T)`，用 Euler 局部引理取零点阶，得到 `∑ cᵢ rᵢ = 0`。

**位置说明**：原题的关系给在 `Ω(K⁄C)` 上。特征零下 `K ⁄ E` 可分，故 `E` 上的每个
`C`-导子都可沿 `K ⁄ E` 延拓（[DerivationExtension](./DerivationExtension.lean) 的 Zorn 证明：
代数单步用 `Differential.differentialFiniteDimensional`，超越单步用
`RatFuncDiff.ratFuncDerivation`）。于是 `Ω(E⁄C) → Ω(K⁄C)` 的关系可以拉回，
验收出口的假设直接是原题中的 `Ω(K⁄C)` 形式。
-/

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxRowRelation

open Polynomial
open FormalDerivative
open AxN2Norm RatFuncDeriv
open scoped Differential

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

variable {ι : Type*} [Fintype ι]
variable (x : ι → K) (y : ι → Kˣ)
variable {B : Set ↥(AxModel.coordField D hD x y)}
variable {w : ↥(AxModel.coordField D hD x y)}
variable (hB : IsTranscendenceBasis (constantSubfield D hD)
  ((↑) : B → ↥(AxModel.coordField D hD x y)))
variable (hw : w ∈ B)

/-! ## 模型上层域上的微分结构 -/

/-- 把 `d/dT` 经 `e : k(T) ≃ F` 搬到 `F` 上的函数。 -/
noncomputable def modelDerivFun :
    ↥(AxModel.topField D hD x y B w) → ↥(AxModel.topField D hD x y B w) :=
  fun z => (AxModel.modelEquiv D hD x y hB hw)
    (RatFuncDeriv.ratFuncDerivation ((AxModel.modelEquiv D hD x y hB hw).symm z))

/-- `F = k(w)` 上的微分结构：把 `k(T)` 上的 `d/dT` 经 `e` 搬过去。 -/
noncomputable def modelDifferential : Differential ↥(AxModel.topField D hD x y B w) where
  deriv :=
    { toFun := modelDerivFun D hD x y hB hw
      map_add' := by
        intro a b
        show modelDerivFun D hD x y hB hw (a + b) =
          modelDerivFun D hD x y hB hw a + modelDerivFun D hD x y hB hw b
        simp only [modelDerivFun, map_add]
      map_smul' := by
        intro n a
        show modelDerivFun D hD x y hB hw (n • a) =
          n • modelDerivFun D hD x y hB hw a
        simp only [modelDerivFun, map_zsmul]
      map_one_eq_zero' := by
        show modelDerivFun D hD x y hB hw 1 = 0
        simp only [modelDerivFun, map_one, Derivation.map_one_eq_zero, map_zero]
      leibniz' := by
        intro a b
        show modelDerivFun D hD x y hB hw (a * b) =
          a • modelDerivFun D hD x y hB hw b + b • modelDerivFun D hD x y hB hw a
        simp only [modelDerivFun, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
          AlgEquiv.apply_symm_apply] }

/-- 搬运后的导数逐点等于 `modelDerivFun`。 -/
theorem modelDifferential_apply (z : ↥(AxModel.topField D hD x y B w)) :
    letI := modelDifferential D hD x y hB hw
    z′ = modelDerivFun D hD x y hB hw z := rfl

/-- 搬过去之后，`e.symm` 把导数送回 `d/dT`。 -/
theorem modelEquiv_symm_deriv (z : ↥(AxModel.topField D hD x y B w)) :
    letI := modelDifferential D hD x y hB hw
    (AxModel.modelEquiv D hD x y hB hw).symm z′ =
      RatFuncDeriv.ratFuncDerivation
        ((AxModel.modelEquiv D hD x y hB hw).symm z) := by
  letI := modelDifferential D hD x y hB hw
  rw [modelDifferential_apply]
  exact AlgEquiv.symm_apply_apply _ _

/-- 搬运后的导数杀死系数域 `k`：`k` 中元素在 `F` 中的像导数为零。 -/
theorem modelDifferential_algebraMap (a : ↥(AxModel.baseField D hD x y B w)) :
    letI := modelDifferential D hD x y hB hw
    (algebraMap ↥(AxModel.baseField D hD x y B w) ↥(AxModel.topField D hD x y B w) a)′ = 0 := by
  letI := modelDifferential D hD x y hB hw
  have h := modelDifferential_apply D hD x y hB hw
    (algebraMap ↥(AxModel.baseField D hD x y B w) ↥(AxModel.topField D hD x y B w) a)
  rw [h]
  change (AxModel.modelEquiv D hD x y hB hw)
      (RatFuncDeriv.ratFuncDerivation ((AxModel.modelEquiv D hD x y hB hw).symm
        ((algebraMap ↥(AxModel.baseField D hD x y B w) ↥(AxModel.topField D hD x y B w)) a))) = 0
  rw [AlgEquiv.commutes, RatFunc.algebraMap_eq_C, RatFuncDeriv.ratFuncDerivation_C]
  exact map_zero _

/-! ## 坐标域上的配对形式与求值 -/

/-- 坐标域上的配对形式 `ωᵢ = dlog yᵢ - dxᵢ ∈ Ω(E⁄C)`。 -/
noncomputable def coordPairingForm (i : ι) :
    KaehlerDifferential ↥(constantSubfield D hD) ↥(AxModel.coordField D hD x y) :=
  ((⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩ :
      ↥(AxModel.coordField D hD x y))⁻¹) •
      KaehlerDifferential.D ↥(constantSubfield D hD) ↥(AxModel.coordField D hD x y)
        ⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩
    - KaehlerDifferential.D ↥(constantSubfield D hD) ↥(AxModel.coordField D hD x y)
        ⟨x i, AxModel.mem_coordField_x D hD x y i⟩

/-- 任意 `C`-导子在配对形式上的取值。 -/
theorem lift_coordPairingForm (δ : Derivation ↥(constantSubfield D hD)
    ↥(AxModel.coordField D hD x y) ↥(AxModel.coordField D hD x y)) (i : ι) :
    Derivation.liftKaehlerDifferential δ (coordPairingForm D hD x y i) =
      (⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩ :
        ↥(AxModel.coordField D hD x y))⁻¹ * δ ⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩
      - δ ⟨x i, AxModel.mem_coordField_x D hD x y i⟩ := by
  unfold coordPairingForm
  rw [map_sub, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D]
  rfl

/-! ## 求值非退化与 `Ω(K⁄C) → Ω(E⁄C)` 的关系下降 -/

/-- 求值非退化：若一个 Kähler 形式对所有导子求值为零，则它为零。 -/
theorem kaehler_eq_zero_of_forall_lift_eq_zero {F W : Type*} [Field F] [Field W] [Algebra F W]
    {θ : KaehlerDifferential F W}
    (h : ∀ δ : Derivation F W W, Derivation.liftKaehlerDifferential δ θ = 0) : θ = 0 := by
  by_contra hθ
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero W hθ
  let e := KaehlerDifferential.linearMapEquivDerivation (R := F) (S := W) (M := W)
  let δ : Derivation F W W := e φ
  have hφ' : Derivation.liftKaehlerDifferential δ θ = φ θ := by
    change e.symm δ θ = φ θ
    rw [LinearEquiv.symm_apply_apply]
  exact hφ (by rw [← hφ']; exact h δ)

/-- **Kähler 微分不变性**：坐标域上的常系数关系由 `Ω(K⁄C)` 中的关系推出。

若 `∑ cᵢ ωᵢ = 0` 在 `Ω(K⁄C)` 中成立，则它在坐标域 `Ω(E⁄C)` 中也成立。
证明：取坐标域上使求值非零的导子 `δ`（若不存在则形式为零，与假设矛盾），
用 [DerivationExtension.exists_derivation_extension](./DerivationExtension.lean) 把 `δ`
延拓到 `K`，在 `Ω(K⁄C)` 的关系上求值，再沿 `E → K` 的单射下降。 -/
theorem coord_relation_of_K_relation (c : ι → ↥(constantSubfield D hD))
    (hrel : ∑ i, (c i : K) • pairingForm D hD (x i) (y i) = 0) :
    ∑ i, (c i : ↥(AxModel.coordField D hD x y)) • coordPairingForm D hD x y i = 0 := by
  classical
  let Ck := ↥(constantSubfield D hD)
  let kE := ↥(AxModel.coordField D hD x y)
  let xx : ι → kE := fun i => ⟨x i, AxModel.mem_coordField_x D hD x y i⟩
  let yy : ι → kE := fun i => ⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩
  by_contra hne
  have hex : ∃ δ : Derivation Ck kE kE,
      Derivation.liftKaehlerDifferential δ
        (∑ i, (c i : kE) • coordPairingForm D hD x y i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (kaehler_eq_zero_of_forall_lift_eq_zero fun δ => h δ)
  obtain ⟨δ, hδ⟩ := hex
  obtain ⟨dK, hdK⟩ := DerivationExtension.exists_derivation_extension
    (F := Ck) (E := kE) (K := K) δ
  -- 在 `K` 中对关系求值
  have h0 : ∑ i, (c i : K) • (dK (y i) / (y i) - dK (x i)) = 0 := by
    have h := congrArg (Derivation.liftKaehlerDifferential dK) hrel
    rw [map_zero] at h
    have h' : ∑ i, (c i : K) •
        Derivation.liftKaehlerDifferential dK (pairingForm D hD (x i) (y i)) = 0 := by
      rw [← h, map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (map_smul (Derivation.liftKaehlerDifferential dK) (c i : K)
          (pairingForm D hD (x i) (y i))).symm
    calc ∑ i, (c i : K) • (dK (y i) / (y i) - dK (x i))
        = ∑ i, (c i : K) •
            Derivation.liftKaehlerDifferential dK (pairingForm D hD (x i) (y i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show dK (y i) / (y i) - dK (x i) =
            Derivation.liftKaehlerDifferential dK (pairingForm D hD (x i) (y i)) from
            (AxN2Forms.evalAt_pairingForm D hD dK (x i) (y i)).symm]
      _ = 0 := h'
  have hdKy : ∀ i, dK (y i) = algebraMap kE K (δ (yy i)) := by
    intro i
    have h := hdK (yy i)
    rwa [show algebraMap kE K (yy i) = (y i : K) from rfl] at h
  have hdKx : ∀ i, dK (x i) = algebraMap kE K (δ (xx i)) := by
    intro i
    have h := hdK (xx i)
    rwa [show algebraMap kE K (xx i) = x i from rfl] at h
  -- 把和式写成 `kE` 中元素在 `K` 中的像
  have hpush : (algebraMap kE K)
      (∑ i, (c i : kE) • ((yy i)⁻¹ * δ (yy i) - δ (xx i))) = 0 := by
    rw [map_sum, ← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_sub,
      map_mul, map_inv₀, hdKy i, hdKx i,
      show algebraMap kE K (yy i) = (y i : K) from rfl,
      show (algebraMap kE K) (c i : kE) = (c i : K) from rfl]
    rw [div_eq_mul_inv, smul_eq_mul]
    ring
  have hzero : ∑ i, (c i : kE) • ((yy i)⁻¹ * δ (yy i) - δ (xx i)) = 0 :=
    (algebraMap kE K).injective (by rw [hpush, map_zero])
  refine hδ ?_
  have hsum : Derivation.liftKaehlerDifferential δ
      (∑ i, (c i : kE) • coordPairingForm D hD x y i) =
      ∑ i, (c i : kE) • ((yy i)⁻¹ * δ (yy i) - δ (xx i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, lift_coordPairingForm]
  rw [hsum, hzero]

/-! ## 模型导子、正规闭包与迹/范数 -/

/-- 规范选取的微分结构与相容性一起取出，避免 `letI` 与 `def` 的透明度失配。 -/
@[irreducible] noncomputable def diffPair (F K : Type*) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Differential F] [CharZero F] :
    {_a : Differential K // DifferentialAlgebra F K} :=
  ⟨Differential.differentialFiniteDimensional (F := F) (K := K),
    Differential.differentialAlgebraFiniteDimensional (F := F) (K := K)⟩

/-- **迹与对数范数**：把坐标域上的常系数关系压回模型上层域。

假设 `∑ cᵢ · (yᵢ′/yᵢ − xᵢ′) = 0` 在 `E` 中成立，则
`∑ cᵢ · ((N yᵢ)′/(N yᵢ) − (Tr xᵢ)′) = 0` 在 `F` 中成立。 -/
theorem trace_norm_relation
    {F E N : Type*} [Field F] [Field E] [Field N]
    [Algebra F E] [Algebra E N] [Algebra F N] [IsScalarTower F E N]
    [FiniteDimensional F E] [FiniteDimensional E N] [FiniteDimensional F N]
    [IsGalois F N] [CharZero F] [Differential F] [Differential E] [Differential N]
    [DifferentialAlgebra F E] [DifferentialAlgebra E N] [DifferentialAlgebra F N]
    {ι : Type*} [Fintype ι] (x y : ι → E) (hy : ∀ i, y i ≠ 0) (c : ι → F)
    (h : ∑ i, c i • ((y i)′ / (y i) - (x i)′) = 0) :
    ∑ i, c i • (Differential.logDeriv (Algebra.norm F (y i)) -
      (Algebra.trace F E (x i))′) = 0 := by
  have h2 : ∑ i, c i • Algebra.trace F E ((y i)′ / (y i) - (x i)′) = 0 := by
    calc ∑ i, c i • Algebra.trace F E ((y i)′ / (y i) - (x i)′)
        = Algebra.trace F E (∑ i, c i • ((y i)′ / (y i) - (x i)′)) := by
          rw [map_sum]
          exact (Finset.sum_congr rfl fun i _ => (map_smul (Algebra.trace F E) (c i) _).symm)
      _ = Algebra.trace F E 0 := by rw [h]
      _ = 0 := map_zero _
  calc ∑ i, c i • (Differential.logDeriv (Algebra.norm F (y i)) -
        (Algebra.trace F E (x i))′)
      = ∑ i, c i • Algebra.trace F E ((y i)′ / (y i) - (x i)′) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sub, ← AxTraceNorm.logDeriv_norm (F := F) (E := E) (N := N) (z := y i) (hy i),
          ← AxTraceNorm.trace_deriv (F := F) (E := E) (N := N) (z := x i)]
    _ = 0 := h2

section ModelRow

variable (hB : IsTranscendenceBasis (constantSubfield D hD)
  ((↑) : B → ↥(AxModel.coordField D hD x y)))
variable (hw : w ∈ B)

/-- **同一行消去常系数关系**：模型给出的整数行与每条坐标域上的常系数微分关系正交。 -/
theorem modelRow_annihilates_constant_relations    (c : ι → ↥(constantSubfield D hD))
    (hrel : ∑ i, (c i : ↥(AxModel.coordField D hD x y)) •
      coordPairingForm D hD x y i = 0) :
    ∑ i, c i * (AxModelRow.modelRow D hD x y hB hw i :
      ↥(constantSubfield D hD)) = 0 := by
  classical
  let Ck := ↥(constantSubfield D hD)
  let kF := ↥(AxModel.topField D hD x y B w)
  let kE := ↥(AxModel.coordField D hD x y)
  let kbase := ↥(AxModel.baseField D hD x y B w)
  let xx : ι → kE := fun i => ⟨x i, AxModel.mem_coordField_x D hD x y i⟩
  let yy : ι → kE := fun i => ⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩
  -- 1. `F` 上的模型导子，沿有限维扩张延拓到 `E`
  letI : Differential kF := modelDifferential D hD x y hB hw
  haveI hfin : FiniteDimensional kF kE :=
    AxModelRow.finiteDimensional_topField D hD x y hB hw
  let dE := diffPair kF kE
  letI : Differential kE := dE.1
  haveI hDAFE : DifferentialAlgebra kF kE := dE.2
  -- 2. 正规闭包 `N`
  let L := AlgebraicClosure kE
  let N : IntermediateField kF L := IntermediateField.normalClosure kF kE L
  haveI hAlgE : Algebra.IsAlgebraic kF kE := Algebra.IsAlgebraic.of_finite kF kE
  haveI hNfin : FiniteDimensional kF N := inferInstance
  haveI hNormal : Normal kF N := by
    have hsplit : ∀ z : kE, ((minpoly kF z).map (algebraMap kF L)).Splits :=
      fun _ => IsAlgClosed.splits _
    exact IsNormalClosure.normal (h := Algebra.IsAlgebraic.isNormalClosure_normalClosure
      (F := kF) (K := kE) (L := L) hsplit)
  haveI hSep : Algebra.IsSeparable kF N := inferInstance
  haveI hGal : IsGalois kF N := isGalois_iff.mpr ⟨hSep, hNormal⟩
  haveI hENfin : FiniteDimensional kE N := Module.Finite.of_restrictScalars_finite kF kE N
  let dN := diffPair kF N
  letI : Differential N := dN.1
  haveI hDAFN : DifferentialAlgebra kF N := dN.2
  haveI hDAEN : DifferentialAlgebra kE N :=
    { deriv_algebraMap := fun a => by
        have h := AxDerivCompatibility.deriv_algHom_apply_eq
          (F := kF) (E := kE) (L := N) (IsScalarTower.toAlgHom kF kE N)
          (Algebra.IsSeparable.isSeparable kF a)
        simpa using h }
  -- 3. 常数在 `E` 中的像被模型导子杀死
  have hbase : ∀ a : Ck, algebraMap Ck kE a ∈ AxModel.baseField D hD x y B w := fun a =>
    IntermediateField.algebraMap_mem (S := AxModel.baseField D hD x y B w) a
  have htop : ∀ a : Ck, algebraMap Ck kE a ∈ AxModel.topField D hD x y B w := fun a =>
    IntermediateField.algebraMap_mem (S := AxModel.topField D hD x y B w)
      (⟨algebraMap Ck kE a, hbase a⟩ : kbase)
  let cc : ι → kF := fun i => ⟨algebraMap Ck kE (c i), htop (c i)⟩
  let ck : ι → kbase := fun i => ⟨algebraMap Ck kE (c i), hbase (c i)⟩
  have hconstF : ∀ a : Ck, (⟨algebraMap Ck kE a, htop a⟩ : kF)′ = 0 := by
    intro a
    have hcoe : (⟨algebraMap Ck kE a, htop a⟩ : kF) =
        algebraMap kbase kF (⟨algebraMap Ck kE a, hbase a⟩ : kbase) := rfl
    rw [hcoe, modelDifferential_algebraMap]
  have hkill : ∀ a : Ck, (algebraMap Ck kE a)′ = 0 := by
    intro a
    have hcoe : algebraMap Ck kE a = algebraMap kF kE (⟨algebraMap Ck kE a, htop a⟩ : kF) := rfl
    rw [hcoe, DifferentialAlgebra.deriv_algebraMap, hconstF a, map_zero]
  -- 4. 把关系求值到坐标域
  let δ : Derivation Ck kE kE :=
    { toFun := fun z => z′
      map_add' := fun a b => map_add (Differential.deriv (R := kE)) a b
      map_smul' := fun a z => by
        have ha : (algebraMap Ck kE a)′ = 0 := hkill a
        simp only [Algebra.smul_def]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, mul_zero, add_zero]
        rfl
      map_one_eq_zero' := Derivation.map_one_eq_zero (Differential.deriv (R := kE))
      leibniz' := fun a b => Derivation.leibniz (Differential.deriv (R := kE)) a b }
  have hErel : ∑ i, (c i : kE) • ((yy i)′ / (yy i) - (xx i)′) = 0 := by
    have h := congrArg (fun θ => Derivation.liftKaehlerDifferential δ θ) hrel
    rw [map_zero, map_sum] at h
    have h2 : ∑ i, (c i : kE) •
        Derivation.liftKaehlerDifferential δ (coordPairingForm D hD x y i) = 0 := by
      rw [← h]
      exact Finset.sum_congr rfl fun i _ =>
        (map_smul (Derivation.liftKaehlerDifferential δ) (c i : kE)
          (coordPairingForm D hD x y i)).symm
    have hterm : ∀ i, Derivation.liftKaehlerDifferential δ (coordPairingForm D hD x y i) =
        (yy i)′ / (yy i) - (xx i)′ := by
      intro i
      rw [lift_coordPairingForm, div_eq_mul_inv]
      change (yy i)⁻¹ * (yy i)′ - (xx i)′ = (yy i)′ * (yy i)⁻¹ - (xx i)′
      ring
    calc ∑ i, (c i : kE) • ((yy i)′ / (yy i) - (xx i)′)
        = ∑ i, (c i : kE) •
            Derivation.liftKaehlerDifferential δ (coordPairingForm D hD x y i) :=
          Finset.sum_congr rfl fun i _ => by rw [hterm i]
      _ = 0 := h2
  -- 5. 迹与对数范数压回 `F`
  have hyy : ∀ i, yy i ≠ 0 := fun i h =>
    (y i).ne_zero (congrArg Subtype.val h)
  have hcc : ∀ i, algebraMap kF kE (cc i) = (c i : kE) := fun i => rfl
  have hFrel : ∑ i, cc i •
      (Differential.logDeriv (Algebra.norm kF (yy i)) -
        (Algebra.trace kF kE (xx i))′) = 0 := by
    refine trace_norm_relation (N := N) xx yy hyy cc ?_
    rw [← hErel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, hcc i, Algebra.smul_def]
    rfl
  -- 6. 把 `∑ cᵢ dlog(N yᵢ)` 整理成某元素的导数
  have hd : ∀ i, (cc i • Algebra.trace kF kE (xx i))′ =
      cc i • (Algebra.trace kF kE (xx i))′ := by
    intro i
    have hc : (cc i)′ = 0 := hconstF (c i)
    have hself : algebraMap kF kF (cc i) = cc i := by simp
    rw [Algebra.smul_def, hself, Derivation.leibniz, hc, smul_zero, add_zero,
      Algebra.smul_def, hself]
  have hsum_deriv : (∑ i, cc i • Algebra.trace kF kE (xx i))′ =
      ∑ i, cc i • (Algebra.trace kF kE (xx i))′ := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hd i
  have hF' : ∑ i, cc i • Differential.logDeriv (Algebra.norm kF (yy i)) =
      (∑ i, cc i • Algebra.trace kF kE (xx i))′ := by
    have hsub : ∑ i, cc i •
          (Differential.logDeriv (Algebra.norm kF (yy i)) -
            (Algebra.trace kF kE (xx i))′) =
        ∑ i, cc i • Differential.logDeriv (Algebra.norm kF (yy i)) -
          ∑ i, cc i • (Algebra.trace kF kE (xx i))′ := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    rw [hsub] at hFrel
    rw [hsum_deriv]
    exact sub_eq_zero.mp hFrel
  -- 7. 经模型等价回到 `k(T)`，调用 Euler 局部引理
  let e := AxModel.modelEquiv D hD x y hB hw
  let H : ι → RatFunc kbase := fun i => e.symm (Algebra.norm kF (yy i))
  let G : RatFunc kbase := e.symm (∑ i, cc i • Algebra.trace kF kE (xx i))
  have hHne : ∀ i, H i ≠ 0 := by
    intro i h0
    have hne : Algebra.norm kF (yy i) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (hyy i)
    refine hne ?_
    have h := congrArg e h0
    rwa [AlgEquiv.apply_symm_apply, map_zero] at h
  have hterm2 : ∀ i, e.symm (cc i • Differential.logDeriv (Algebra.norm kF (yy i))) =
      ck i • (ratFuncDerivation (H i) / H i) := by
    intro i
    have hself : algebraMap kF kF (cc i) = cc i := by simp
    rw [Algebra.smul_def, hself, map_mul]
    have hc : e.symm (cc i) = algebraMap kbase (RatFunc kbase) (ck i) := by
      have hcoe : cc i = algebraMap kbase kF (ck i) := rfl
      rw [hcoe, AlgEquiv.commutes]
    rw [hc, Algebra.smul_def]
    congr 1
    rw [Differential.logDeriv, map_div₀, modelEquiv_symm_deriv D hD x y hB hw]
  have hRat : ∑ i, ck i • (ratFuncDerivation (H i) / H i) = ratFuncDerivation G := by
    calc ∑ i, ck i • (ratFuncDerivation (H i) / H i)
        = ∑ i, e.symm (cc i • Differential.logDeriv (Algebra.norm kF (yy i))) :=
          (Finset.sum_congr rfl fun i _ => (hterm2 i).symm)
      _ = e.symm (∑ i, cc i • Differential.logDeriv (Algebra.norm kF (yy i))) := by
          rw [map_sum]
      _ = e.symm ((∑ i, cc i • Algebra.trace kF kE (xx i))′) := by rw [hF']
      _ = ratFuncDerivation G := by
          rw [modelEquiv_symm_deriv D hD x y hB hw]
  have hEuler := AxResidueOrder.euler_local_lemma (k := kbase) H hHne ck G hRat
  -- 8. 从 `k` 降回常数域 `C`
  have hrow : ∀ i, AxModelRow.modelRow D hD x y hB hw i = ordZero kbase (H i) :=
    fun i => rfl
  have hmap : algebraMap Ck kbase
      (∑ i, c i * (AxModelRow.modelRow D hD x y hB hw i : Ck)) =
      ∑ i, ck i * (ordZero kbase (H i) : kbase) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    have h1 : algebraMap Ck kbase (c i) = ck i := rfl
    have h2 : algebraMap Ck kbase (AxModelRow.modelRow D hD x y hB hw i : Ck) =
        (ordZero kbase (H i) : kbase) := by
      rw [map_intCast, hrow i]
    rw [h1, h2]
  rw [← hmap] at hEuler
  exact (algebraMap Ck kbase).injective (by rw [hEuler, map_zero])

/-- **同一行，任意有限 `n`（验收出口）**：对每个非零整数向量 `a`，由原题数据
（坐标域 `E = C(xᵢ, yᵢ)` 与乘法独立性）构造同一个模型、同一个整数行 `r`，使

* `∑ aᵢ rᵢ = [E : k(w)] ≠ 0`（检测）；
* `r` 消去每一条原题中的常系数微分关系 `∑ cᵢ ωᵢ = 0`（`cᵢ ∈ C`）；这里
  `ωᵢ = dlog yᵢ − dxᵢ ∈ Ω(K⁄C)` 是**原字段**上的形式，而不是拉回到坐标域的版本：
  由 [coord_relation_of_K_relation](./AxRowRelation.lean) 把关系降到 `Ω(E⁄C)`。 -/
theorem exists_row_detecting_and_annihilating
    (a : ι → ℤ) (ha : a ≠ 0)
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ constantSubfield D hD → b = 0) :
    ∃ (B : Set ↥(AxModel.coordField D hD x y))
      (hB : IsTranscendenceBasis (constantSubfield D hD)
        ((↑) : B → ↥(AxModel.coordField D hD x y)))
      (hw : AxModel.prodW D hD x y a ∈ B)
      (r : ι → ℤ),
      (∑ i, a i * r i = (Module.finrank
        ↥(AxModel.topField D hD x y B (AxModel.prodW D hD x y a))
        ↥(AxModel.coordField D hD x y) : ℤ)) ∧
      (Module.finrank
        ↥(AxModel.topField D hD x y B (AxModel.prodW D hD x y a))
        ↥(AxModel.coordField D hD x y) : ℤ) ≠ 0 ∧
      (∀ c : ι → ↥(constantSubfield D hD),
        (∑ i, (c i : K) • pairingForm D hD (x i) (y i) = 0) →
        ∑ i, c i * (r i : ↥(constantSubfield D hD)) = 0) := by
  obtain ⟨B, hB, hw, hdet⟩ := AxModelRow.exists_modelRow_detects D hD x y a ha hind
  exact ⟨B, hB, hw, fun i => AxModelRow.modelRow D hD x y hB hw i, hdet.1, hdet.2,
    fun c hrel => modelRow_annihilates_constant_relations D hD x y hB hw c
      (coord_relation_of_K_relation D hD x y c hrel)⟩

end ModelRow

end AxRowRelation

end FormalDerivativeSchanuel

