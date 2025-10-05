import FormalDerivative.Algebra.FunctionFieldInfinityMonogenicLocal
import FormalDerivative.Algebra.FunctionFieldInfinityNorm

/-!
# 整本原元与 conductor 非零（导子化路线第六块：去单原素假设的第一步）

一般有限可分函数域 `K/F(X)` 不假设整数环单原素。本文件提供两条基础输入：

1. **整本原元存在**：存在 `θ ∈ O_K` 使 `F(X)(θ) = K`（域意义生成）。
   证明：本原元定理给出 `α`，经 `IsIntegral.exists_multiple_integral_of_isLocalization`
   把 `α` 乘以 `F[X]` 中非零元 `m` 使之整化（`F(X)(mα) = F(X)(α) = K`）。
2. **conductor 含非零元**：整数环作为底环有限生成模，对每个生成元清除其
   `θ`-表示式的分母（`exists_polynomial_clear_denoms`），公共分母即属于
   `conductor` 的非零元。

这两条把第五块中 `hmon`（环单原素）假设替换为 `(θ, hmono, c)` 数据：
conductor 损失项进入典范除子候选，从而对**任意**有限可分函数域完成装配。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

/-! ## 多项式通分 -/

/-- **多项式通分**（一般分式环）：`r ∈ Frac(R)[T]` 可写成 `q / d`，
`q ∈ R[T]`、`d ∈ R∖0`：`map (algebraMap R S) q = C (algebraMap R S d) * r`。 -/
theorem exists_polynomial_clear_denoms {R S : Type*} [CommRing R] [IsDomain R] [Field S]
    [Algebra R S] [IsFractionRing R S] (r : S[X]) :
    ∃ (d : R⁰) (q : R[X]),
      Polynomial.map (algebraMap R S) q =
        Polynomial.C (algebraMap R S (d : R)) * r := by
  classical
  induction r using Polynomial.induction_on' with
  | add p q ihp ihq =>
      obtain ⟨dp, qp, hp⟩ := ihp
      obtain ⟨dq, qq, hq⟩ := ihq
      refine ⟨dp * dq, qp * C (dq : R) + qq * C (dp : R), ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, Submonoid.coe_mul, RingHom.map_mul (algebraMap R S), Polynomial.C_mul]
      rw [hp, hq]
      ring
  | monomial n c =>
      obtain ⟨a, b, hb, hc⟩ := IsFractionRing.div_surjective (A := R) c
      have hb0 : (algebraMap R S b) ≠ 0 := by
        intro hh
        exact (mem_nonZeroDivisors_iff_ne_zero.mp hb)
          (IsFractionRing.injective R S (by simpa using hh))
      refine ⟨⟨b, hb⟩, C a * X ^ n, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ← hc]
      rw [Polynomial.C_mul_monomial, mul_div_cancel₀ _ hb0, Polynomial.X_pow_eq_monomial,
        Polynomial.C_mul_monomial, mul_one]

/-! ## 整本原元存在 -/

/-- **整本原元存在（有限图）**：存在整数环元素 `θ` 使 `K = F(X)(θ)`。 -/
theorem exists_integral_field_generator :
    ∃ θ : ringOfIntegers F K, Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤ := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F⟮X⟯ K
  obtain ⟨m, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (R := F[X]) (S := K)
      (nonZeroDivisors F[X]) (α : K) (IsIntegral.of_finite F⟮X⟯ α)
  set θ : K := (m : F[X]) • α with hθdef
  refine ⟨⟨θ, hm⟩, ?_⟩
  simp only [Subtype.coe_mk]
  have hm0 : (m : F[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.2
  have hm1 : (algebraMap F[X] F⟮X⟯ (m : F[X])) ≠ 0 :=
    fun hh => hm0 (IsFractionRing.injective F[X] F⟮X⟯ (by simpa using hh))
  have h1 : Algebra.adjoin F⟮X⟯ {(α : K)} = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element (IsIntegral.of_finite F⟮X⟯ α).isAlgebraic hα
  have hθ : (θ : K) = (algebraMap F[X] F⟮X⟯ (m : F[X])) • α := by
    rw [hθdef, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]
  rw [← h1]
  apply le_antisymm
  · refine Algebra.adjoin_le_iff.mpr ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, hθ]
    exact (Algebra.adjoin F⟮X⟯ {(α : K)}).smul_mem
      (Algebra.subset_adjoin (Set.mem_singleton _)) (algebraMap F[X] F⟮X⟯ (m : F[X]))
  · refine Algebra.adjoin_le_iff.mpr ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    have h3 : (α : K) = (algebraMap F[X] F⟮X⟯ (m : F[X]))⁻¹ • θ := by
      rw [hθ, smul_smul, inv_mul_cancel₀ hm1, one_smul]
    rw [hx, h3]
    exact (Algebra.adjoin F⟮X⟯ {(θ : K)}).smul_mem
      (Algebra.subset_adjoin (Set.mem_singleton _))
      ((algebraMap F[X] F⟮X⟯ (m : F[X]))⁻¹)

/-- **整本原元存在（无穷远图）**。 -/
theorem exists_integral_field_generator_infinity :
    ∃ θ : InfinityIntegers F K, Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤ := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ↥(infinityChartField F K) K
  obtain ⟨m, hm⟩ :=
    @IsIntegral.exists_multiple_integral_of_isLocalization
      (↥(infinityPolynomials F K)) inferInstance
      (nonZeroDivisors ↥(infinityPolynomials F K))
      K inferInstance inferInstance
      (↥(infinityChartField F K)) inferInstance inferInstance inferInstance
      inferInstance (infinityChart_tower F K)
      (α : K) (IsIntegral.of_finite ↥(infinityChartField F K) α)
  set θ : K := (m : ↥(infinityPolynomials F K)) • α with hθdef
  refine ⟨⟨θ, hm⟩, ?_⟩
  simp only [Subtype.coe_mk]
  have hm0 : (m : ↥(infinityPolynomials F K)) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp m.2
  have hm1 : (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
      (m : ↥(infinityPolynomials F K))) ≠ 0 :=
    fun hh => hm0 (IsFractionRing.injective ↥(infinityPolynomials F K)
      ↥(infinityChartField F K) (by simpa using hh))
  have h1 : Algebra.adjoin ↥(infinityChartField F K) {(α : K)} = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element
      (IsIntegral.of_finite ↥(infinityChartField F K) α).isAlgebraic hα
  have hθ : (θ : K) = (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
      (m : ↥(infinityPolynomials F K))) • α := by
    haveI : IsScalarTower ↥(infinityPolynomials F K) ↥(infinityChartField F K) K :=
      infinityChart_tower F K
    rw [hθdef]
    simp only [Algebra.smul_def]
    congr 1
  rw [← h1]
  apply le_antisymm
  · refine Algebra.adjoin_le_iff.mpr ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, hθ]
    exact (Algebra.adjoin ↥(infinityChartField F K) {(α : K)}).smul_mem
      (Algebra.subset_adjoin (Set.mem_singleton _))
      (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (m : ↥(infinityPolynomials F K)))
  · refine Algebra.adjoin_le_iff.mpr ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    have h3 : (α : K) = (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (m : ↥(infinityPolynomials F K)))⁻¹ • θ := by
      haveI : IsScalarTower ↥(infinityPolynomials F K) ↥(infinityChartField F K) K :=
        infinityChart_tower F K
      rw [hθ, smul_smul, inv_mul_cancel₀ hm1, one_smul]
    rw [hx, h3]
    exact (Algebra.adjoin ↥(infinityChartField F K) {(θ : K)}).smul_mem
      (Algebra.subset_adjoin (Set.mem_singleton _))
      ((algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)
        (m : ↥(infinityPolynomials F K)))⁻¹)

/-! ## conductor 含非零元 -/

/-- **conductor 含非零元（有限图）**：整本原元 `θ` 的 conductor 作为整数环理想非零。 -/
theorem exists_mem_conductor_ne_zero (θ : ringOfIntegers F K)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) :
    ∃ c : ringOfIntegers F K, c ≠ 0 ∧ c ∈ conductor F[X] θ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F[X]) (M := ringOfIntegers F K)
  have hspan : (⊤ : Submodule F[X] (ringOfIntegers F K)) =
      Submodule.span F[X] (↑s : Set (ringOfIntegers F K)) := hs.symm
  -- 每个生成元有分母使其落入 `F[X]⟨θ⟩`
  have hgen : ∀ b ∈ (↑s : Set (ringOfIntegers F K)),
      ∃ d : F[X], d ≠ 0 ∧ (d : F[X]) • b ∈ Algebra.adjoin F[X] {θ} := by
    intro b hb
    have hb' : (b : K) ∈ Algebra.adjoin F⟮X⟯ {(θ : K)} := by
      rw [hmono]
      exact Set.mem_univ _
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb'
    obtain ⟨r, hr⟩ := hb'
    obtain ⟨d, q, hdq⟩ :=
      exists_polynomial_clear_denoms (R := F[X]) (S := F⟮X⟯) r
    refine ⟨(d : F[X]), mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
    have h1 : (algebraMap F[X] K (d : F[X])) * (b : K) =
        Polynomial.aeval (θ : K) (Polynomial.map (algebraMap F[X] F⟮X⟯) q) := by
      rw [hdq, Polynomial.aeval_mul, Polynomial.aeval_C, ← hr,
        IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K]
      rfl
    have h2 : Polynomial.aeval (θ : K) (Polynomial.map (algebraMap F[X] F⟮X⟯) q) =
        ((Polynomial.aeval θ q : ringOfIntegers F K) : K) := by
      rw [Polynomial.aeval_map_algebraMap, aeval_integers_cast]
    have h4 : (d : F[X]) • b = Polynomial.aeval θ q := by
      have h5 : ((d : F[X]) • b : K) = ((Polynomial.aeval θ q : ringOfIntegers F K) : K) := by
        rw [Algebra.smul_def, h1, h2]
      exact Subtype.ext h5
    rw [h4]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  obtain ⟨D, hD⟩ : ∃ D : {b : ringOfIntegers F K // b ∈ (↑s : Set (ringOfIntegers F K))} → F[X],
      ∀ b, D b ≠ 0 ∧ (D b : F[X]) • (b : ringOfIntegers F K) ∈
        Algebra.adjoin F[X] {θ} := by
    choose D hD using hgen
    exact ⟨fun b => D b b.2, fun b => hD b b.2⟩
  set c : ringOfIntegers F K :=
      s.attach.prod (fun b => algebraMap F[X] (ringOfIntegers F K) (D b)) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, Finset.prod_ne_zero_iff]
    intro b hb
    intro he
    exact (hD b).1 (IsFractionRing.injective F[X] F⟮X⟯
      ((algebraMap F⟮X⟯ K).injective (by
        have := congrArg (fun w : ringOfIntegers F K => (w : K)) he
        simpa [IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K] using this)))
  refine ⟨c, hc0, ?_⟩
  rw [mem_conductor_iff]
  intro z
  have hz : ∀ b ∈ (↑s : Set (ringOfIntegers F K)),
      c * b ∈ Algebra.adjoin F[X] {θ} := by
    intro b hb
    have hmem : (⟨b, hb⟩ : {x // x ∈ (↑s : Set (ringOfIntegers F K))}) ∈ s.attach :=
      Finset.mem_attach s ⟨b, hb⟩
    have h1 : c * b =
        (s.attach.erase ⟨b, hb⟩).prod (fun b' => algebraMap F[X] (ringOfIntegers F K) (D b')) *
          ((D ⟨b, hb⟩ : F[X]) • b) := by
      rw [hcdef, ← Finset.prod_erase_mul s.attach _ hmem, mul_assoc, ← Algebra.smul_def]
    rw [h1]
    refine Subalgebra.mul_mem _
        ((Algebra.adjoin F[X] {θ}).prod_mem ?_) (hD ⟨b, hb⟩).2
    intro b' _
    exact Subalgebra.algebraMap_mem _ _
  let N : Submodule F[X] (ringOfIntegers F K) :=
      { carrier := {z | c * z ∈ Algebra.adjoin F[X] {θ}}
        add_mem' := fun {a b} ha hb => by
          have ha' : c * a ∈ Algebra.adjoin F[X] {θ} := ha
          have hb' : c * b ∈ Algebra.adjoin F[X] {θ} := hb
          show c * (a + b) ∈ Algebra.adjoin F[X] {θ}
          rw [mul_add]
          exact Subalgebra.add_mem _ ha' hb'
        zero_mem' := by
          show c * 0 ∈ Algebra.adjoin F[X] {θ}
          rw [mul_zero]
          exact Subalgebra.zero_mem _
        smul_mem' := fun r {x} hx => by
          have hx' : c * x ∈ Algebra.adjoin F[X] {θ} := hx
          show c * (r • x) ∈ Algebra.adjoin F[X] {θ}
          rw [Algebra.smul_def, mul_left_comm c, ← Algebra.smul_def]
          exact (Algebra.adjoin F[X] {θ}).smul_mem hx' r }
  have hsN : (↑s : Set _) ≤ N := fun b hb => hz b hb
  have hzN : z ∈ N :=
    (Submodule.span_le.mpr hsN) (by rw [← hspan]; exact Submodule.mem_top)
  exact hzN

/-- 无穷远多项式子代数到无穷远整数环的代数映射单。 -/
theorem infinityPolynomials_algebraMap_integers_injective :
    Function.Injective (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)) := by
  intro x y hxy
  have hbase : Function.Injective (algebraMap ↥(infinityPolynomials F K) K) := by
    intro a b hab
    exact Subtype.ext hab
  apply hbase
  have hx := IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
    (InfinityIntegers F K) K x
  have hy := IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
    (InfinityIntegers F K) K y
  have h2 := congrArg (algebraMap (InfinityIntegers F K) K) hxy
  rw [← hx, ← hy] at h2
  exact h2

/-- **conductor 含非零元（无穷远图）**。 -/
theorem exists_mem_conductor_infinity_ne_zero (θ : InfinityIntegers F K)
    (hmono : Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} = ⊤) :
    ∃ c : InfinityIntegers F K, c ≠ 0 ∧ c ∈ conductor ↥(infinityPolynomials F K) θ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ↥(infinityPolynomials F K))
      (M := InfinityIntegers F K)
  have hspan : (⊤ : Submodule ↥(infinityPolynomials F K) (InfinityIntegers F K)) =
      Submodule.span ↥(infinityPolynomials F K) (↑s : Set (InfinityIntegers F K)) := hs.symm
  have hgen : ∀ b ∈ (↑s : Set (InfinityIntegers F K)),
      ∃ d : ↥(infinityPolynomials F K), d ≠ 0 ∧
        (d : ↥(infinityPolynomials F K)) • b ∈
          Algebra.adjoin ↥(infinityPolynomials F K) {θ} := by
    intro b hb
    have hb' : (b : K) ∈ Algebra.adjoin ↥(infinityChartField F K) {(θ : K)} := by
      rw [hmono]
      exact Set.mem_univ _
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb'
    obtain ⟨r, hr⟩ := hb'
    obtain ⟨d, q, hdq⟩ := exists_polynomial_clear_denoms
      (R := ↥(infinityPolynomials F K)) (S := ↥(infinityChartField F K)) r
    refine ⟨(d : ↥(infinityPolynomials F K)),
      mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
    have h1 : (algebraMap ↥(infinityPolynomials F K) K (d : _)) * (b : K) =
        Polynomial.aeval (θ : K) (Polynomial.map
          (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)) q) := by
      rw [hdq, Polynomial.aeval_mul, Polynomial.aeval_C, ← hr]
      rw [@IsScalarTower.algebraMap_apply (↥(infinityPolynomials F K))
        (↥(infinityChartField F K)) K inferInstance inferInstance inferInstance
        (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
        inferInstance inferInstance (infinityChart_tower F K)]
      rfl
    have h2 : Polynomial.aeval (θ : K) (Polynomial.map
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K)) q) =
        ((Polynomial.aeval θ q : InfinityIntegers F K) : K) := by
      rw [@Polynomial.aeval_map_algebraMap (↥(infinityPolynomials F K))
        (↥(infinityChartField F K)) K
        inferInstance inferInstance inferInstance
        (inferInstance : Algebra ↥(infinityPolynomials F K) ↥(infinityChartField F K))
        (inferInstance : Algebra ↥(infinityChartField F K) K)
        (inferInstance : Algebra ↥(infinityPolynomials F K) K)
        (infinityChart_tower F K) (θ : K)]
      exact aeval_infinityIntegers_cast F K θ q
    have h4 : (d : ↥(infinityPolynomials F K)) • b = Polynomial.aeval θ q := by
      apply IsFractionRing.injective (InfinityIntegers F K) K
      rw [Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K) (InfinityIntegers F K) K
          (d : ↥(infinityPolynomials F K))]
      exact h1.trans h2
    rw [h4]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  obtain ⟨D, hD⟩ :
      ∃ D : {b : InfinityIntegers F K // b ∈ (↑s : Set (InfinityIntegers F K))} →
        ↥(infinityPolynomials F K),
        ∀ b, D b ≠ 0 ∧
          (D b : ↥(infinityPolynomials F K)) • (b : InfinityIntegers F K) ∈
            Algebra.adjoin ↥(infinityPolynomials F K) {θ} := by
    choose D hD using hgen
    exact ⟨fun b => D b b.2, fun b => hD b b.2⟩
  set c : InfinityIntegers F K :=
      s.attach.prod (fun b =>
        algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (D b)) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, Finset.prod_ne_zero_iff]
    intro b hb
    intro he
    exact (hD b).1 (infinityPolynomials_algebraMap_integers_injective F K he)
  refine ⟨c, hc0, ?_⟩
  rw [mem_conductor_iff]
  intro z
  have hz : ∀ b ∈ (↑s : Set (InfinityIntegers F K)),
      c * b ∈ Algebra.adjoin ↥(infinityPolynomials F K) {θ} := by
    intro b hb
    have hmem : (⟨b, hb⟩ : {x // x ∈ (↑s : Set (InfinityIntegers F K))}) ∈ s.attach :=
      Finset.mem_attach s ⟨b, hb⟩
    have h1 : c * b =
        (s.attach.erase ⟨b, hb⟩).prod (fun b' =>
          algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) (D b')) *
          ((D ⟨b, hb⟩ : ↥(infinityPolynomials F K)) • b) := by
      rw [hcdef, ← Finset.prod_erase_mul s.attach _ hmem, mul_assoc, ← Algebra.smul_def]
    rw [h1]
    refine Subalgebra.mul_mem _
        ((Algebra.adjoin ↥(infinityPolynomials F K) {θ}).prod_mem ?_) (hD ⟨b, hb⟩).2
    intro b' _
    exact Subalgebra.algebraMap_mem _ _
  let N : Submodule ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
      { carrier := {z | c * z ∈ Algebra.adjoin ↥(infinityPolynomials F K) {θ}}
        add_mem' := fun {a b} ha hb => by
          have ha' : c * a ∈ Algebra.adjoin ↥(infinityPolynomials F K) {θ} := ha
          have hb' : c * b ∈ Algebra.adjoin ↥(infinityPolynomials F K) {θ} := hb
          show c * (a + b) ∈ Algebra.adjoin ↥(infinityPolynomials F K) {θ}
          rw [mul_add]
          exact Subalgebra.add_mem _ ha' hb'
        zero_mem' := by
          show c * 0 ∈ Algebra.adjoin ↥(infinityPolynomials F K) {θ}
          rw [mul_zero]
          exact Subalgebra.zero_mem _
        smul_mem' := fun r {x} hx => by
          have hx' : c * x ∈ Algebra.adjoin ↥(infinityPolynomials F K) {θ} := hx
          show c * (r • x) ∈ Algebra.adjoin ↥(infinityPolynomials F K) {θ}
          rw [Algebra.smul_def, mul_left_comm c, ← Algebra.smul_def]
          exact (Algebra.adjoin ↥(infinityPolynomials F K) {θ}).smul_mem hx' r }
  have hsN : (↑s : Set _) ≤ N := fun b hb => hz b hb
  have hzN : z ∈ N :=
    (Submodule.span_le.mpr hsN) (by rw [← hspan]; exact Submodule.mem_top)
  exact hzN

end

end FormalDerivative
