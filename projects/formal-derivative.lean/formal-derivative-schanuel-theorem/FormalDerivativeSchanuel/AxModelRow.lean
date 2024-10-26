import FormalDerivativeSchanuel.AxModel
import FormalDerivativeSchanuel.AxNormGeneral

/-!
# 坐标域模型的有限性准备

为 [AxModel](./AxModel.lean) 的模型补齐 `E / F` 有限性所需的两块基础：

* `finite_coordSet`：生成集 `{xᵢ} ∪ {yᵢ}` 有限；
* `essFiniteType_coordField`：`E` 在 `C` 上本质有限型；
* `basis_subset_topField`：超越基整体包含在 `F = k(w)` 中（于是 `C(B) ⊆ F`）。

尚未接线的两步（下一轮）：

* 由 `basis_subset_topField` 与 `hB.isAlgebraic_field` 证 `E` 在 `F` 上代数
  （需要把 `IntermediateField.adjoin ↥C B` 与 `k⟮w⟯` 识别为同一子域）；
* 从而 `FiniteDimensional ↥F ↥E`，并实例化
  `AxNormGeneral.sum_mul_rowOf_eq_finrank` 得到 `∑ aᵢ rᵢ = [E : F] ≠ 0`。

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

end AxModelRow

end FormalDerivativeSchanuel
