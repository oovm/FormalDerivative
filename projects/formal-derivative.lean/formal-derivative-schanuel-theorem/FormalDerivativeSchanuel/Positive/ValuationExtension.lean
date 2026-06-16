import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.RingTheory.LaurentSeries
import FormalDerivativeSchanuel.Positive.CarlitzSchanuelBinaryG

/-!
# 任意域扩张上的赋值环延拓

给定赋值域 `K`、域扩张 `L/K`，本文件构造 `L` 的 valuation subring `W`，使得
`W.comap (algebraMap K L) = v.valuationSubring`。证明使用 Mathlib 的局部环极大扩张：
先把 `v.valuationSubring` 的极大理想映入其在 `L` 中的像环 `S`，再选择保持这些元素
为非单位的赋值环。

这里不固定扩域赋值的值群；`W.valuation` 的值群可以大于原值群。若需要 `WithZero ℤ`
或 `ℚ` 等具体值群，还要另外证明代数扩张上的值群性质。
-/

namespace FormalDerivativeSchanuel
namespace Positive

open IsLocalRing Valuation

universe u v w

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]

/-- 基域 valuation ring 在 `L` 中的像环。 -/
noncomputable def valuationImageRing (L : Type v) [Field L] [Algebra K L]
    (v : Valuation K Γ) : Subring L :=
  (algebraMap v.valuationSubring L).range

/-- 极大理想在像环中生成的理想。 -/
noncomputable def valuationImageIdeal (L : Type v) [Field L] [Algebra K L]
    (v : Valuation K Γ) : Ideal (valuationImageRing L v) :=
  (IsLocalRing.maximalIdeal v.valuationSubring).map
    ((algebraMap v.valuationSubring L).codRestrict (valuationImageRing L v)
      (fun a => RingHom.mem_range_self _ a))

/-- 极大理想在像环中仍是真理想。 -/
theorem valuationImageIdeal_ne_top (L : Type v) [Field L] [Algebra K L]
    (v : Valuation K Γ) : valuationImageIdeal L v ≠ ⊤ := by
  intro htop
  have h1 : (1 : valuationImageRing L v) ∈ valuationImageIdeal L v := by
    rw [htop]
    exact Submodule.mem_top
  rw [valuationImageIdeal, Ideal.mem_map_iff_of_surjective] at h1
  · obtain ⟨a, ha, halg⟩ := h1
    have halg' : algebraMap v.valuationSubring L a = 1 := congrArg Subtype.val halg
    have haK : (a : K) = 1 := by
      apply FaithfulSMul.algebraMap_injective K L
      simpa using halg'
    have haUnit : IsUnit a := by
      have : a = 1 := Subtype.ext haK
      rw [this]
      exact isUnit_one
    exact (IsLocalRing.mem_maximalIdeal a).mp ha haUnit
  · intro y
    obtain ⟨a, ha⟩ := y.2
    exact ⟨a, Subtype.ext ha⟩

/-- **赋值环延拓存在性**：存在 `W : ValuationSubring L`，其在 `K` 上的拉回恰为
`v.valuationSubring`。 -/
theorem exists_valuationSubring_extension (v : Valuation K Γ) :
    ∃ W : ValuationSubring L, W.comap (algebraMap K L) = v.valuationSubring := by
  let S := valuationImageRing L v
  let I := valuationImageIdeal L v
  have hI : I ≠ ⊤ := valuationImageIdeal_ne_top L v
  obtain ⟨W, hle, hnonunits⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (A := S) (I := I) hI
  have hKV : v.valuationSubring.toSubring ≤ S.comap (algebraMap K L) := by
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  have hKW : v.valuationSubring.toSubring ≤ (W.comap (algebraMap K L)).toSubring :=
    hKV.trans (fun _ hx => hle hx)
  refine ⟨W, ?_⟩
  apply ValuationSubring.toSubring_injective
  apply le_antisymm
  · intro x hx
    by_contra hxv
    have hxinv : x⁻¹ ∈ v.valuationSubring := by
      rcases v.valuationSubring.mem_or_inv_mem x with h | h
      · exact absurd h hxv
      · exact h
    have hxinv_nonunit : x⁻¹ ∈ v.valuationSubring.nonunits := by
      rw [v.valuationSubring.mem_nonunits_iff_or]
      simpa using Or.inr hxv
    let a : v.valuationSubring := ⟨x⁻¹, hxinv⟩
    let b : S := (algebraMap v.valuationSubring L).codRestrict S
      (fun a => RingHom.mem_range_self _ a) a
    have haMax : a ∈ IsLocalRing.maximalIdeal v.valuationSubring :=
      v.valuationSubring.coe_mem_nonunits_iff.mp hxinv_nonunit
    have hbI : b ∈ I := Ideal.mem_map_of_mem _ haMax
    have himage : (b : L) ∈ W.nonunits := hnonunits ⟨b, hbI, rfl⟩
    have hxL : algebraMap K L x ∈ W := hx
    have hxinvL : algebraMap K L x⁻¹ ∈ W := hKW hxinv
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      exact hxv (v.valuationSubring.zero_mem)
    have hunit : IsUnit (⟨algebraMap K L x⁻¹, hxinvL⟩ : W) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨⟨algebraMap K L x, hxL⟩, ?_⟩
      apply Subtype.ext
      change algebraMap K L x⁻¹ * algebraMap K L x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hnotnonunit : algebraMap K L x⁻¹ ∉ W.nonunits := by
      rw [W.mem_nonunits_iff]
      intro hlt
      have hmax : (⟨algebraMap K L x⁻¹, hxinvL⟩ : W) ∈
          IsLocalRing.maximalIdeal W :=
        W.valuation_lt_one_iff _ |>.mpr hlt
      exact (IsLocalRing.mem_maximalIdeal _).mp hmax hunit
    exact hnotnonunit himage
  · exact hKW

/-- 上述赋值环给出 `v` 到 `L` 的具体 valuation 的 `HasExtension` 实例证据。
值群允许扩大为 `W.ValueGroup`。 -/
theorem hasExtension_valuation_comap (v : Valuation K Γ)
    {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    v.HasExtension (W.valuation.comap (algebraMap K L)) := by
  exact ⟨(Valuation.isEquiv_iff_val_le_one).mpr (fun {x} => by
    change v x ≤ 1 ↔ W.valuation (algebraMap K L x) ≤ 1
    rw [W.valuation_le_one_iff, ← W.mem_comap, hW]
    exact v.mem_valuationSubring_iff x)⟩

/-- 为代数闭包选择的一个延拓赋值环。 -/
noncomputable def algebraicClosureValuationSubring (v : Valuation K Γ) :
    ValuationSubring (AlgebraicClosure K) :=
  (exists_valuationSubring_extension (K := K) (L := AlgebraicClosure K) v).choose

theorem algebraicClosureValuationSubring_comap (v : Valuation K Γ) :
    (algebraicClosureValuationSubring v).comap (algebraMap K (AlgebraicClosure K))
      = v.valuationSubring :=
  (exists_valuationSubring_extension (K := K) (L := AlgebraicClosure K) v).choose_spec

/-- 代数闭包上的具体延拓赋值。 -/
noncomputable def algebraicClosureValuation (v : Valuation K Γ) :
    Valuation (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
  (algebraicClosureValuationSubring v).valuation

theorem hasExtension_algebraicClosureValuation (v : Valuation K Γ) :
    v.HasExtension ((algebraicClosureValuation v).comap
      (algebraMap K (AlgebraicClosure K))) :=
  hasExtension_valuation_comap v (algebraicClosureValuationSubring_comap v)

section Completion

/-- 代数闭包及其所选赋值上的完备化。 -/
noncomputable def CInfCompletion (v : Valuation K Γ) :=
  letI : Valued (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  UniformSpace.Completion (AlgebraicClosure K)

noncomputable instance (v : Valuation K Γ) : Field (CInfCompletion v) := by
  unfold CInfCompletion
  letI : Valued (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  infer_instance

noncomputable instance (v : Valuation K Γ) :
    Valued (CInfCompletion v) (algebraicClosureValuationSubring v).ValueGroup := by
  unfold CInfCompletion
  letI : Valued (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  infer_instance

/-- 从基域经代数闭包到完备化的结构映射。 -/
noncomputable def cInfBaseMap (v : Valuation K Γ) : K →+* CInfCompletion v := by
  unfold CInfCompletion
  letI : Valued (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  exact (UniformSpace.Completion.coeRingHom : AlgebraicClosure K →+* _).comp
    (algebraMap K (AlgebraicClosure K))

theorem cInfBaseMap_injective (v : Valuation K Γ) : Function.Injective (cInfBaseMap v) := by
  exact RingHom.injective (cInfBaseMap v)

noncomputable instance (v : Valuation K Γ) : Algebra K (CInfCompletion v) :=
  RingHom.toAlgebra (cInfBaseMap v)

theorem algebraMap_eq_cInfBaseMap (v : Valuation K Γ) :
    algebraMap K (CInfCompletion v) = cInfBaseMap v := rfl

/-- 现有 `k∞=LaurentSeries F` 上的一个具体 `C∞` 候选域。 -/
noncomputable def carlitzCInf (F : Type u) [Field F] [Fintype F] :=
  CInfCompletion (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))

noncomputable instance carlitzCInf_field (F : Type u) [Field F] [Fintype F] :
    Field (carlitzCInf F) := by
  unfold carlitzCInf
  infer_instance

noncomputable instance carlitzCInf_algebra (F : Type u) [Field F] [Fintype F] :
    Algebra (LaurentSeries F) (carlitzCInf F) := by
  unfold carlitzCInf
  infer_instance

/-- 基域到完备化的映射保持所选延拓赋值的限制（值群中的严格不等式等价）。 -/
theorem cInfBaseMap_valuation_le_one_iff (v : Valuation K Γ) (x : K) :
    v x ≤ 1 ↔ Valued.v (cInfBaseMap v x) ≤ 1 := by
  let _ : Valued (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  rw [show Valued.v (cInfBaseMap v x) = algebraicClosureValuation v (algebraMap K _ x) from
    Valued.extensionValuation_apply_coe (algebraMap K (AlgebraicClosure K) x)]
  have hequiv :=
    (hasExtension_valuation_comap v (algebraicClosureValuationSubring_comap v)).val_isEquiv_comap
  exact (Valuation.isEquiv_iff_val_le_one).mp hequiv

noncomputable instance fCInfAlgebra (F : Type u) [Field F] [Fintype F] :
    Algebra F (carlitzCInf F) :=
  RingHom.toAlgebra ((cInfBaseMap (Valued.v :
    Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))).comp
      (algebraMap F (LaurentSeries F)))

/-- `k=F(θ)` 在完整值域中的像。 -/
noncomputable def kCInf (F : Type u) [Field F] [Fintype F] :
    IntermediateField F (carlitzCInf F) :=
  IntermediateField.map
    (AlgHom.mk' (cInfBaseMap (Valued.v :
      Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))) (fun c x => by
      change cInfBaseMap _ ((algebraMap F (LaurentSeries F)) c * x)
        = (cInfBaseMap _ ((algebraMap F (LaurentSeries F)) c)) * cInfBaseMap _ x
      rw [map_mul]
      rfl))
    (OmegaGen.KAdjoinG F)

/-- **完整 `C∞` 上的 Carlitz–Schanuel 目标形状**：基域是 `k=F(θ)` 的像，
`z` 与 `e(z)` 均在完备化值域中，不要求指数值属于 `k` 或 `k̄`。 -/
def CarlitzSchanuelCInfTarget (F : Type u) [Field F] [Fintype F]
    (e : carlitzCInf F → carlitzCInf F) : Prop :=
  ∀ (n : ℕ) (z : Fin n → carlitzCInf F),
    LinearIndependent (kCInf F) z →
    (n : Cardinal) ≤ Algebra.trdeg (kCInf F)
      ↥(IntermediateField.adjoin (kCInf F)
        (Set.range z ∪ Set.range (fun i => e (z i))))

end Completion

end Positive
end FormalDerivativeSchanuel
