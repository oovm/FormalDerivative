import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Algebraic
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
    v.HasExtension (algebraicClosureValuation v) := by
  refine ⟨?_⟩
  exact (hasExtension_valuation_comap v (algebraicClosureValuationSubring_comap v)).val_isEquiv_comap

section AlgebraicContinuity

variable {Δ : Type*} [LinearOrderedCommGroupWithZero Δ]

/-- 对任意目标值群阈值 `γ < 1`，存在非零 `r : K` 与正整数 `n`，使
`w(r) = γ₀^n`。这是代数元赋值定理的直接改写。 -/
theorem exists_base_value_pow_eq_of_isAlgebraic
    (_v : Valuation K Γ) (w : Valuation L Δ) {x : L} (hx : IsAlgebraic K x) :
    ∃ (n : ℕ) (r : K), 0 < n ∧ w x ^ n = w (algebraMap K L r) := by
  obtain ⟨n, r, hn, _, hr⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  exact ⟨n, r, hn, hr⟩

/-- 代数扩张上的赋值在零处连续：每个小于 `1` 的目标单位邻域，都包含某个
基域赋值邻域的像。

证明将目标单位写成 `w(a)/w(b)`，再分别把 `w(a)`、`w(b)` 的某个正幂实现为
基域元素的赋值。合并指数后，`γ^N` 本身是某个基域元素 `r` 的赋值；
取 `δ=v(r)`，并用赋值等价保持严格不等式及 `γ^N≤γ`。 -/
theorem exists_baseValuation_lt_of_extension_unit_of_lt_one
    (v : Valuation K Γ) (w : Valuation L Δ) [v.HasExtension w]
    (halg : ∀ x : L, IsAlgebraic K x)
    (γ : (MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ))ˣ)
    (hγ : (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ)) < 1) :
    ∃ (r : K), r ≠ 0 ∧ ∀ z : K, v z < v r →
      w (algebraMap K L z) <
        MonoidWithZeroHom.ValueGroup₀.embedding (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := w.exists_div_eq_of_unit γ
  have ha0 : w a ≠ 0 := ne_of_gt ha
  have hb0 : w b ≠ 0 := ne_of_gt hb
  obtain ⟨na, ra, hna, hra⟩ :=
    exists_base_value_pow_eq_of_isAlgebraic v w (halg a)
  obtain ⟨nb, rb, hnb, hrb⟩ :=
    exists_base_value_pow_eq_of_isAlgebraic v w (halg b)
  have hra0 : w (algebraMap K L ra) ≠ 0 := by rw [← hra]; exact pow_ne_zero na ha0
  have hrb0 : w (algebraMap K L rb) ≠ 0 := by rw [← hrb]; exact pow_ne_zero nb hb0
  have hra_ne : ra ≠ 0 := by
    intro h
    subst ra
    simp at hra0
  have hrb_ne : rb ≠ 0 := by
    intro h
    subst rb
    simp at hrb0
  let N := na * nb
  let r : K := ra ^ nb / rb ^ na
  have hr_ne : r ≠ 0 := div_ne_zero (pow_ne_zero nb hra_ne) (pow_ne_zero na hrb_ne)
  have hN : N ≠ 0 := Nat.mul_ne_zero hna.ne' hnb.ne'
  have hγpos : (0 : Δ) <
      MonoidWithZeroHom.ValueGroup₀.embedding
        (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ)) := by
    have h := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
      (f := (w : L →*₀ Δ)) (a := 0) (b := γ) (Units.zero_lt γ)
    simpa using h
  have hγΔ1 : MonoidWithZeroHom.ValueGroup₀.embedding
      (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ)) < 1 := by
    have h := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
      (f := (w : L →*₀ Δ)) hγ
    simpa using h
  have habΔ : w a / w b = MonoidWithZeroHom.ValueGroup₀.embedding
      (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ)) := by
    rw [← w.embedding_restrict a, ← w.embedding_restrict b, ← map_div₀]
    exact congrArg _ hab
  have hrval : w (algebraMap K L r) =
      (MonoidWithZeroHom.ValueGroup₀.embedding
        (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ))) ^ N := by
    simp only [r, map_div₀, map_pow]
    rw [← hra, ← hrb, ← habΔ, div_pow]
    rw [← pow_mul, ← pow_mul]
    congr 2
    exact mul_comm nb na
  refine ⟨r, hr_ne, fun z hz => ?_⟩
  have hzr : w (algebraMap K L z) < w (algebraMap K L r) := by
    have hequiv := Valuation.HasExtension.val_isEquiv_comap (vR := v) (vA := w)
    exact (Valuation.IsEquiv.lt_iff_lt hequiv).mp hz
  rw [hrval] at hzr
  exact lt_of_lt_of_le hzr (pow_le_of_le_one hγpos.le hγΔ1.le hN)

/-- 任意目标单位阈值的基域邻域版本。`γ≥1` 时取 `r=1`，由 `w(z)≤1`
或直接利用赋值等价即可。 -/
theorem exists_baseValuation_lt_of_extension_unit
    (v : Valuation K Γ) (w : Valuation L Δ) [v.HasExtension w]
    (halg : ∀ x : L, IsAlgebraic K x)
    (γ : (MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ))ˣ) :
    ∃ (r : K), r ≠ 0 ∧ ∀ z : K, v z < v r →
      w (algebraMap K L z) <
        MonoidWithZeroHom.ValueGroup₀.embedding (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ)) := by
  by_cases hγ : (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ)) < 1
  · exact exists_baseValuation_lt_of_extension_unit_of_lt_one v w halg γ hγ
  · refine ⟨1, one_ne_zero, fun z hz => ?_⟩
    have hz1 : v z < 1 := by simpa using hz
    have hzmap : w (algebraMap K L z) < 1 :=
      (Valuation.HasExtension.val_map_lt_one_iff v w z).mpr hz1
    have hγ1 : 1 ≤ (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ)) := le_of_not_gt hγ
    have hγΔ : (1 : Δ) ≤ MonoidWithZeroHom.ValueGroup₀.embedding
        (γ : MonoidWithZeroHom.ValueGroup₀ (w : L →*₀ Δ)) := by
      have h := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (w : L →*₀ Δ)).monotone hγ1
      simpa using h
    exact lt_of_lt_of_le hzmap hγΔ

/-- 基域到代数闭包的 `algebraMap` 在零处连续。 -/
theorem continuousAt_algebraMap_zero_of_isAlgebraic
    [Valued K Γ] [Valued L Δ]
    [Valuation.HasExtension (Valued.v : Valuation K Γ) (Valued.v : Valuation L Δ)]
    [Algebra.IsAlgebraic K L] :
    ContinuousAt (algebraMap K L) 0 := by
  rw [ContinuousAt, map_zero]
  apply (Filter.HasBasis.tendsto_iff (f := algebraMap K L)
    (Valued.hasBasis_nhds_zero K Γ) (Valued.hasBasis_nhds_zero L Δ)).mpr
  intro γ _
  obtain ⟨r, hr, hcontrol⟩ :=
    exists_baseValuation_lt_of_extension_unit (Valued.v : Valuation K Γ) Valued.v
      (fun x => Algebra.IsAlgebraic.isAlgebraic x) γ
  refine ⟨Units.mk0 (Valued.v.restrict r) ?_, trivial, fun z hz => ?_⟩
  · simpa using hr
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [Valuation.restrict_lt_iff_lt_embedding] at hz ⊢
  change Valued.v z < MonoidWithZeroHom.ValueGroup₀.embedding
    (Units.val (Units.mk0 (Valued.v.restrict r) _)) at hz
  simp only [Units.val_mk0, Valuation.embedding_restrict] at hz
  exact hcontrol z hz

/-- 基域到代数闭包的 `algebraMap` 全局连续。 -/
theorem continuous_algebraMap_of_isAlgebraic
    [Valued K Γ] [Valued L Δ]
    [Valuation.HasExtension (Valued.v : Valuation K Γ) (Valued.v : Valuation L Δ)]
    [Algebra.IsAlgebraic K L] :
    Continuous (algebraMap K L) :=
  continuous_of_continuousAt_zero (algebraMap K L)
    continuousAt_algebraMap_zero_of_isAlgebraic

end AlgebraicContinuity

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

noncomputable instance (v : Valuation K Γ) : NonarchimedeanAddGroup (CInfCompletion v) := by
  unfold CInfCompletion
  letI : Valued (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  haveI : NonarchimedeanRing (AlgebraicClosure K) :=
    (algebraicClosureValuation v).subgroups_basis.nonarchimedean
  infer_instance

noncomputable instance (v : Valuation K Γ) : CompleteSpace (CInfCompletion v) := by
  unfold CInfCompletion
  infer_instance

noncomputable instance (v : Valuation K Γ) : IsTopologicalRing (CInfCompletion v) := by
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

/-- 赋值基域到所选完备化的结构映射连续。 -/
theorem continuous_cInfBaseMap_valued [Valued K Γ] :
    Continuous (cInfBaseMap (Valued.v : Valuation K Γ)) := by
  let v : Valuation K Γ := Valued.v
  unfold cInfBaseMap CInfCompletion
  letI : Valued (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  have hext := hasExtension_algebraicClosureValuation v
  have hmap : Continuous (algebraMap K (AlgebraicClosure K)) := by
    let _ : v.HasExtension (algebraicClosureValuation v) := hext
    exact continuous_algebraMap_of_isAlgebraic (K := K) (L := AlgebraicClosure K)
      (Γ := Γ) (Δ := (algebraicClosureValuationSubring v).ValueGroup)
  exact UniformSpace.Completion.continuous_coe (AlgebraicClosure K) |>.comp hmap

noncomputable instance (v : Valuation K Γ) : Algebra K (CInfCompletion v) :=
  RingHom.toAlgebra (cInfBaseMap v)

theorem algebraMap_eq_cInfBaseMap (v : Valuation K Γ) :
    algebraMap K (CInfCompletion v) = cInfBaseMap v := rfl

/-- 现有 `k∞=LaurentSeries F` 上的一个具体 `C∞` 候选域。 -/
noncomputable abbrev carlitzCInf (F : Type u) [Field F] [Fintype F] :=
  CInfCompletion (Valued.v : Valuation (LaurentSeries F) (WithZero (Multiplicative ℤ)))

noncomputable instance carlitzCInf_field (F : Type u) [Field F] [Fintype F] :
    Field (carlitzCInf F) := by
  unfold carlitzCInf
  infer_instance

noncomputable instance carlitzCInf_algebra (F : Type u) [Field F] [Fintype F] :
    Algebra (LaurentSeries F) (carlitzCInf F) := by
  unfold carlitzCInf
  infer_instance

noncomputable instance carlitzCInf_charP (F : Type u) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] : CharP (carlitzCInf F) p :=
  charP_of_injective_ringHom (cInfBaseMap_injective
    (Valued.v : Valuation (LaurentSeries F) _)) p

noncomputable instance carlitzCInf_topologicalRing (F : Type u) [Field F] [Fintype F] :
    IsTopologicalRing (carlitzCInf F) := by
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

/-- 基域赋值与完备化赋值沿 `cInfBaseMap` 构成赋值扩张。 -/
theorem cInf_hasExtension_base (v : Valuation K Γ) :
    v.HasExtension (Valued.v : Valuation (CInfCompletion v)
      (algebraicClosureValuationSubring v).ValueGroup) := by
  refine ⟨(Valuation.isEquiv_iff_val_le_one).mpr ?_⟩
  intro x
  exact cInfBaseMap_valuation_le_one_iff v x

/-- 完备化中每个元素的赋值都由代数闭包中的某个元素实现。 -/
theorem exists_cInf_valuation_eq_algebraicClosure (v : Valuation K Γ) (z : CInfCompletion v) :
    ∃ a : AlgebraicClosure K,
      Valued.v z = algebraicClosureValuation v a := by
  unfold CInfCompletion at z ⊢
  let _ : Valued (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  exact Valued.exists_coe_eq_v z

/-- 完备化值群的代数挠性：每个 `w(z)` 的某个正幂等于基域元素的赋值。 -/
theorem exists_cInf_pow_eq_baseValuation (v : Valuation K Γ)
    (z : CInfCompletion v) :
    ∃ (N : ℕ) (r : K), 0 < N ∧
      Valued.v z ^ N = Valued.v (cInfBaseMap v r) := by
  obtain ⟨a, ha⟩ := exists_cInf_valuation_eq_algebraicClosure v z
  obtain ⟨N, r, hN, hr⟩ := exists_base_value_pow_eq_of_isAlgebraic v
    (algebraicClosureValuation v) (Algebra.IsAlgebraic.isAlgebraic a)
  refine ⟨N, r, hN, ?_⟩
  rw [ha, hr]
  unfold cInfBaseMap CInfCompletion
  let _ : Valued (AlgebraicClosure K) (algebraicClosureValuationSubring v).ValueGroup :=
    Valued.mk' (algebraicClosureValuation v)
  exact (Valued.extensionValuation_apply_coe (algebraMap K (AlgebraicClosure K) r)).symm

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
      rw [map_mul]))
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
