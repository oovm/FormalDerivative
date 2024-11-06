import FormalDerivativeSchanuel.AxModel
import FormalDerivativeSchanuel.AxNormGeneral

/-!
# 坐标域模型的有限性与检测行

把 [AxModel](./AxModel.lean) 的模型补上 `E / F` 的有限性，并实例化
`AxNormGeneral.sum_mul_rowOf_eq_finrank`：

* `finite_coordSet`：生成集 `{xᵢ} ∪ {yᵢ}` 有限；
* `essFiniteType_coordField`：`E` 在 `C` 上本质有限型；
* `basis_subset_topField`：超越基整体落在 `F = k(w)` 内；
* `topField_restrictScalars_eq_adjoin_basis`：`F = k(w)` 限制标量后正是 `C(B)`；
* `algebraic_topField`：`E` 在 `F` 上代数；
* `finiteDimensional_topField`：`[E : F] < ∞`；
* `modelRow`：`rᵢ = ord₀ (e⁻¹ (N_{E/F} yᵢ))`；
* `sum_mul_modelRow`、`exists_modelRow_detects`：同一行满足 `∑ aᵢ rᵢ = [E : F] ≠ 0`。

消去常系数关系（留数一侧）不在此文件。
-/

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxModelRow

open Polynomial
open FormalDerivative

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

local notation "Ck" => constantSubfield D hD

variable {ι : Type*} [Fintype ι]

/-- 坐标域的生成集是有限集。 -/
theorem finite_coordSet (x : ι → K) (y : ι → Kˣ) :
    Finite ↥((Set.range x) ∪ (Set.range fun i => (y i : K))) := by
  classical
  rw [show ((Set.range x) ∪ (Set.range fun i => (y i : K)))
      = Set.range (fun p : ι × Bool => bif p.2 then x p.1 else (y p.1 : K)) by
    ext z
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨(i, true), rfl⟩
      · exact ⟨(i, false), rfl⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩]
  exact Set.finite_range _

/-- 坐标域在 `C` 上本质有限型。 -/
theorem essFiniteType_coordField (x : ι → K) (y : ι → Kˣ) :
    Algebra.EssFiniteType ↥Ck ↥(AxModel.coordField D hD x y) := by
  classical
  have hfin : ((Set.range x) ∪ (Set.range fun i => (y i : K))).Finite :=
    (Set.finite_range x).union (Set.finite_range _)
  exact IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite hfin)

/-- 超越基包含在模型上层域 `F = k(w)` 中。 -/
theorem basis_subset_topField (x : ι → K) (y : ι → Kˣ)
    {B : Set ↥(AxModel.coordField D hD x y)}
    {w : ↥(AxModel.coordField D hD x y)} (hw : w ∈ B) :
    B ⊆ (AxModel.topField D hD x y B w : Set ↥(AxModel.coordField D hD x y)) := by
  intro b hb
  by_cases hbw : b = w
  · subst hbw
    exact IntermediateField.subset_adjoin ↥(AxModel.baseField D hD x y B b) _
      (Set.mem_singleton b)
  · have hbk : b ∈ AxModel.baseField D hD x y B w :=
      IntermediateField.subset_adjoin ↥Ck _ (show b ∈ B \ {w} from ⟨hb, hbw⟩)
    exact (AxModel.topField D hD x y B w).algebraMap_mem ⟨b, hbk⟩

/-- `F = k(w)` 与 `C(B)` 是同一子域：把 `F` 的限制标量还原为 `adjoin C B`。 -/
theorem topField_restrictScalars_eq_adjoin_basis (x : ι → K) (y : ι → Kˣ)
    {B : Set ↥(AxModel.coordField D hD x y)}
    {w : ↥(AxModel.coordField D hD x y)} (hw : w ∈ B) :
    (AxModel.topField D hD x y B w).restrictScalars ↥Ck =
      IntermediateField.adjoin ↥Ck B := by
  have h := IntermediateField.adjoin_adjoin_left (F := ↥Ck) (S := B \ {w})
    ({w} : Set ↥(AxModel.coordField D hD x y))
  rw [show AxModel.topField D hD x y B w =
      IntermediateField.adjoin ↥(IntermediateField.adjoin ↥Ck (B \ {w}))
        ({w} : Set ↥(AxModel.coordField D hD x y)) from rfl, h]
  congr 1
  ext z
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hzB, _⟩ | rfl)
    · exact hzB
    · exact hw
  · intro hz
    by_cases hzw : z = w
    · exact Or.inr hzw
    · exact Or.inl ⟨hz, hzw⟩

/-- `E` 在 `F = k(w)` 上代数。 -/
theorem algebraic_topField (x : ι → K) (y : ι → Kˣ)
    {B : Set ↥(AxModel.coordField D hD x y)}
    (hB : IsTranscendenceBasis ↥Ck ((↑) : B → ↥(AxModel.coordField D hD x y)))
    {w : ↥(AxModel.coordField D hD x y)} (hw : w ∈ B) :
    Algebra.IsAlgebraic ↥(AxModel.topField D hD x y B w)
      ↥(AxModel.coordField D hD x y) := by
  have h1 : Algebra.IsAlgebraic ↥(IntermediateField.adjoin ↥Ck B)
      ↥(AxModel.coordField D hD x y) := by
    have h := hB.isAlgebraic_field (F := ↥Ck) (E := ↥(AxModel.coordField D hD x y))
      (x := ((↑) : B → ↥(AxModel.coordField D hD x y)))
    rw [Subtype.range_val] at h
    exact h
  rw [← topField_restrictScalars_eq_adjoin_basis D hD x y hw] at h1
  exact h1

/-- `[E : F] < ∞`。 -/
theorem finiteDimensional_topField (x : ι → K) (y : ι → Kˣ)
    {B : Set ↥(AxModel.coordField D hD x y)}
    (hB : IsTranscendenceBasis ↥Ck ((↑) : B → ↥(AxModel.coordField D hD x y)))
    {w : ↥(AxModel.coordField D hD x y)} (hw : w ∈ B) :
    FiniteDimensional ↥(AxModel.topField D hD x y B w)
      ↥(AxModel.coordField D hD x y) := by
  haveI hEssC : Algebra.EssFiniteType ↥Ck ↥(AxModel.coordField D hD x y) :=
    essFiniteType_coordField D hD x y
  have hEss : Algebra.EssFiniteType ↥(AxModel.topField D hD x y B w)
      ↥(AxModel.coordField D hD x y) := by
    letI : Algebra ↥Ck ↥(AxModel.topField D hD x y B w) :=
      (IntermediateField.restrictScalars ↥Ck (AxModel.topField D hD x y B w)).algebra
    haveI : IsScalarTower ↥Ck ↥(AxModel.topField D hD x y B w)
        ↥(AxModel.coordField D hD x y) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Algebra.EssFiniteType.of_comp ↥Ck ↥(AxModel.topField D hD x y B w)
      ↥(AxModel.coordField D hD x y)
  have hAlg := algebraic_topField D hD x y hB hw
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
    (F := ↥(AxModel.topField D hD x y B w)) (E := ↥(AxModel.coordField D hD x y))

/-- 模型给出的整数行：`rᵢ = ord₀ (e⁻¹ (N_{E/F} yᵢ))`。 -/
noncomputable abbrev modelRow (x : ι → K) (y : ι → Kˣ)
    {B : Set ↥(AxModel.coordField D hD x y)}
    (hB : IsTranscendenceBasis ↥Ck ((↑) : B → ↥(AxModel.coordField D hD x y)))
    {w : ↥(AxModel.coordField D hD x y)} (hw : w ∈ B) : ι → ℤ :=
  fun i => AxNormGeneral.rowOf (AxModel.modelEquiv D hD x y hB hw)
    (⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩ :
      ↥(AxModel.coordField D hD x y))

/-- **检测**：同一模型的整数行满足 `∑ aᵢ rᵢ = [E : F] ≠ 0`。 -/
theorem sum_mul_modelRow (x : ι → K) (y : ι → Kˣ) (a : ι → ℤ)
    {B : Set ↥(AxModel.coordField D hD x y)}
    (hB : IsTranscendenceBasis ↥Ck ((↑) : B → ↥(AxModel.coordField D hD x y)))
    {w : ↥(AxModel.coordField D hD x y)} (hw : w ∈ B)
    (hprod : algebraMap ↥(AxModel.topField D hD x y B w)
      ↥(AxModel.coordField D hD x y)
        (IntermediateField.AdjoinSimple.gen ↥(AxModel.baseField D hD x y B w) w) =
      ∏ i, (⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩ :
        ↥(AxModel.coordField D hD x y)) ^ a i) :
    (∑ i, a i * modelRow D hD x y hB hw i =
        (Module.finrank ↥(AxModel.topField D hD x y B w)
          ↥(AxModel.coordField D hD x y) : ℤ)) ∧
      (Module.finrank ↥(AxModel.topField D hD x y B w)
        ↥(AxModel.coordField D hD x y) : ℤ) ≠ 0 := by
  haveI := finiteDimensional_topField D hD x y hB hw
  have he := AxModel.modelEquiv_X D hD x y hB hw
  have hy : ∀ i, (⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩ :
      ↥(AxModel.coordField D hD x y)) ≠ 0 := by
    intro i h
    exact (y i).ne_zero (congrArg Subtype.val h)
  simpa [modelRow] using
    (AxNormGeneral.sum_mul_rowOf_eq_finrank
      (AxModel.modelEquiv D hD x y hB hw) he hy a hprod)

/-- **从原题数据构造检测行**：对任意 `a ≠ 0`，乘积 `w = ∏ yᵢ ^ aᵢ` 可扩入超越基 `B`，
同一模型的整数行 `r` 满足 `∑ aᵢ rᵢ = [E : F] ≠ 0`。 -/
theorem exists_modelRow_detects (x : ι → K) (y : ι → Kˣ) (a : ι → ℤ) (ha : a ≠ 0)
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0) :
    ∃ (B : Set ↥(AxModel.coordField D hD x y))
      (hB : IsTranscendenceBasis ↥Ck ((↑) : B → ↥(AxModel.coordField D hD x y)))
      (hw : AxModel.prodW D hD x y a ∈ B),
      (∑ i, a i * modelRow D hD x y hB hw i =
        (Module.finrank
          ↥(AxModel.topField D hD x y B (AxModel.prodW D hD x y a))
          ↥(AxModel.coordField D hD x y) : ℤ)) ∧
      (Module.finrank
        ↥(AxModel.topField D hD x y B (AxModel.prodW D hD x y a))
        ↥(AxModel.coordField D hD x y) : ℤ) ≠ 0 := by
  obtain ⟨B, hwB, hB⟩ := AxModel.exists_transcendenceBasis_containing D hD x y ha hind
  refine ⟨B, hB, hwB, sum_mul_modelRow D hD x y a hB hwB ?_⟩
  rw [IntermediateField.AdjoinSimple.algebraMap_gen]
  apply Subtype.ext
  push_cast
  rfl

end AxModelRow

end FormalDerivativeSchanuel
