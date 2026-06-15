import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Extension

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

end Positive
end FormalDerivativeSchanuel
