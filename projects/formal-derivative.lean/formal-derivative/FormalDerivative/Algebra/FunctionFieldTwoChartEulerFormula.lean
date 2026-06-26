import FormalDerivative.Algebra.FunctionFieldTwoChartEulerScaled
import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree

/-!
# 实际两图 Euler 公式的最终装配

令 `C=F[Y]·b0`、`D=B∞`、`E=Y^N B∞⊆C∩D`。
两次格替换给出
`χ(C)-χ(E)=dim(C/E)=degY detP`,
`χ(D)-χ(E)=dim(D/E)=rN`,
故 `χ(D)=r+rN-degY detP`。
-/

namespace FormalDerivative

open Module Submodule

open scoped Polynomial RatFunc nonZeroDivisors Matrix
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
  (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))

local instance twoChartFormulaPolynomialTower :
    IsScalarTower F ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance twoChartFormulaIntegersKTower :
    IsScalarTower F (InfinityIntegers F K) K := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [show algebraMap F (InfinityIntegers F K) c =
      algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K)
        (algebraMap F ↥(infinityPolynomials F K) c) from rfl,
    ← IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
      (InfinityIntegers F K) K,
    ← IsScalarTower.algebraMap_apply F ↥(infinityPolynomials F K) K c]

local notation "N" => twoChartTransitionN F K ι b0 bInf
local notation "Y" => infinityChartX F K

/-- `E=Y^N B∞` 在 `K` 中的 `F`-子模。 -/
noncomputable def twoChartScaledBInfF
    (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
    (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K)) :
    Submodule F K :=
  Submodule.map (IsScalarTower.toAlgHom F (InfinityIntegers F K) K).toLinearMap
    ((twoChartScaledBInfIdeal F K b0 bInf).restrictScalars F)

/-- `E≤C`。 -/
theorem twoChartScaledBInfF_le_C :
    twoChartScaledBInfF F K b0 bInf ≤ twoChartCF F K ι b0 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
  change y ∈ twoChartScaledBInfIdeal F K b0 bInf at hy
  let φ : InfinityIntegers F K →ₗ[↥(infinityPolynomials F K)] K :=
    (IsScalarTower.toAlgHom ↥(infinityPolynomials F K)
      (InfinityIntegers F K) K).toLinearMap
  have hspan : twoChartScaledBInfIdeal F K b0 bInf ≤
      (twoChartC F K ι b0).comap φ := by
    rw [twoChartScaledBInfIdeal, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change Y ^ N • (bInf j : K) ∈ twoChartC F K ι b0
    rw [Algebra.smul_def, twoChartY_pow_algebraMap_eq]
    exact powY_twoChartBInf_basis_mem_C F K ι b0 bInf j
  exact hspan hy

/-- 嵌入 `B∞↪K` 的 `F`-线性版本。 -/
noncomputable def twoChartBInfKMaps : InfinityIntegers F K →ₗ[F] K :=
  (IsScalarTower.toAlgHom F (InfinityIntegers F K) K).toLinearMap

theorem twoChartBInfKMaps_injective : Function.Injective (twoChartBInfKMaps F K) := by
  intro x y hxy
  apply IsFractionRing.injective (InfinityIntegers F K) K
  exact hxy

/-- `E=Y^N B∞` 在 `B∞` 中的像恰为 `twoChartScaledBInfF`。 -/
theorem twoChartScaledBInfF_eq_map :
    twoChartScaledBInfF F K b0 bInf =
      Submodule.map (twoChartBInfKMaps F K)
        (Submodule.restrictScalars F (twoChartScaledBInfIdeal F K b0 bInf)) := rfl

/-- 把 `B∞` 映入 `K` 的 `A∞`-线性映射。 -/
noncomputable def twoChartBInfKA : InfinityIntegers F K →ₗ[↥(infinityPolynomials F K)] K :=
  (IsScalarTower.toAlgHom ↥(infinityPolynomials F K) (InfinityIntegers F K) K).toLinearMap

/-- `E` 在 `K` 中就是 `Y^N bInf_j` 的 `A∞`-张成（再限制标量到 `F`）。 -/
theorem twoChartScaledBInfF_eq_restrict_map :
    twoChartScaledBInfF F K b0 bInf =
      (Submodule.map (twoChartBInfKA F K)
        (twoChartScaledBInfIdeal F K b0 bInf)).restrictScalars F := by
  rw [twoChartScaledBInfF, Submodule.restrictScalars_map]
  rfl

/-- `E` 作为 `C` 的 `F`-子模映入 `K` 后与 `twoChartScaledBInfF` 相同。 -/
theorem twoChartScaledBInfF_eq_map_C :
    twoChartScaledBInfF F K b0 bInf =
      Submodule.map ((twoChartC F K ι b0).subtype.restrictScalars F)
        (Submodule.restrictScalars F (twoChartScaledBInfInC F K b0 bInf)) := by
  rw [twoChartScaledBInfF]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y ∈ twoChartScaledBInfIdeal F K b0 bInf at hy
    let φ : InfinityIntegers F K →ₗ[↥(infinityPolynomials F K)] K := twoChartBInfKA F K
    have hmemC : twoChartScaledBInfIdeal F K b0 bInf ≤
        (twoChartC F K ι b0).comap φ := by
      rw [twoChartScaledBInfIdeal, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change Y ^ N • (bInf j : K) ∈ twoChartC F K ι b0
      rw [Algebra.smul_def, twoChartY_pow_algebraMap_eq]
      exact powY_twoChartBInf_basis_mem_C F K ι b0 bInf j
    let yC : ↥(twoChartC F K ι b0) := ⟨φ y, hmemC hy⟩
    have hyC : yC ∈ twoChartScaledBInfInC F K b0 bInf := by
      induction hy using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          exact Submodule.subset_span ⟨j, rfl⟩
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul a x _ hx => exact Submodule.smul_mem _ a hx
    exact ⟨yC, hyC, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    change y ∈ twoChartScaledBInfInC F K b0 bInf at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact ⟨twoChartScaledBInfBasisElement F K b0 bInf j,
          Submodule.subset_span ⟨j, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add x y _ _ hx hy =>
        obtain ⟨x', hx', hxval⟩ := hx
        obtain ⟨y', hy', hyval⟩ := hy
        refine ⟨x' + y', add_mem hx' hy', ?_⟩
        change twoChartBInfKA F K (x' + y') = ((x + y : ↥(twoChartC F K ι b0)) : K)
        change (algebraMap (InfinityIntegers F K) K) (x' + y') = (x : K) + (y : K)
        rw [map_add]
        exact congrArg₂ (· + ·) hxval hyval
    | smul a x _ hx =>
        obtain ⟨x', hx', hxval⟩ := hx
        refine ⟨a • x', Submodule.smul_mem _ a hx', ?_⟩
        change twoChartBInfKA F K (a • x') = ((a • x : ↥(twoChartC F K ι b0)) : K)
        change (algebraMap (InfinityIntegers F K) K)
          (algebraMap ↥(infinityPolynomials F K) (InfinityIntegers F K) a * x') =
            (algebraMap ↥(infinityPolynomials F K) K a) * (x : K)
        rw [map_mul]
        change (algebraMap ↥(infinityPolynomials F K) K a) *
          (algebraMap (InfinityIntegers F K) K x') = _
        rw [show (algebraMap (InfinityIntegers F K) K) x' = (x : K) from hxval]

/-- `B∞↪K` 的值域是 `twoChartBInf` 的 `F`-子模。 -/
theorem twoChartBInfKMaps_range :
    LinearMap.range (twoChartBInfKMaps F K) = (twoChartBInf F K).toSubmodule := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hz
    exact ⟨⟨z, hz⟩, rfl⟩

/-- `C` 作为 `K` 的 `F`-子模，与其 `A∞`-版本的底层相同。 -/
theorem twoChartCF_eq_restrict_C :
    twoChartCF F K ι b0 = (twoChartC F K ι b0).restrictScalars F := rfl

#print axioms twoChartScaledBInfF_le_C

namespace TwoChartEulerReplacement

/-- 若 `φ : M →ₗ[F] K` 单射且其像包含 `D`，则 `D` 中模去 `E=map φ N`
的商同构于 `M/N`。 -/
noncomputable def quotientSubmoduleMapEquiv
    {M : Type*} [AddCommGroup M] [Module F M]
    (φ : M →ₗ[F] K) (hφ : Function.Injective φ)
    (N₀ : Submodule F M) {D : Submodule F K}
    (hD : LinearMap.range φ = D)
    (_hED : Submodule.map φ N₀ ≤ D) :
    (D ⧸ eSub F K D (Submodule.map φ N₀)) ≃ₗ[F] (M ⧸ N₀) := by
  let E : Submodule F K := Submodule.map φ N₀
  let φD : M →ₗ[F] D := φ.codRestrict D (fun m => by
    rw [← hD]
    exact LinearMap.mem_range_self φ m)
  have hφD : Function.Surjective φD := by
    rintro ⟨z, hz⟩
    have hzrange : z ∈ LinearMap.range φ := by rw [hD]; exact hz
    obtain ⟨m, rfl⟩ := hzrange
    exact ⟨m, rfl⟩
  let ψ : M →ₗ[F] (D ⧸ eSub F K D E) := (eSub F K D E).mkQ.comp φD
  have hψ : Function.Surjective ψ := by
    intro q
    obtain ⟨d, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨m, rfl⟩ := hφD d
    exact ⟨m, rfl⟩
  have hker : LinearMap.ker ψ = N₀ := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    change Submodule.comap (φ.codRestrict D _) (E.submoduleOf D) = N₀
    ext m
    change φ m ∈ E ↔ m ∈ N₀
    have hcomap := Submodule.comap_map_eq_of_injective hφ N₀
    change m ∈ Submodule.comap φ E ↔ m ∈ N₀
    rw [hcomap]
  exact ((Submodule.quotEquivOfEq N₀ (LinearMap.ker ψ) hker.symm).trans
    (ψ.quotKerEquivOfSurjective hψ)).symm

/-- `E≤D`、`D/E` 有限，且 `H0(E)` 被有限维的 `H0(C)` 控制时，`H0(D)` 有限。
证明把 `H0(D)` 映入 `D/E`；像有限，核包含于 `H0(E)`。 -/
theorem finiteDimensional_h0_of_quotient
    {D E C : Submodule F K} (hED : E ≤ D) (hEC : E ≤ C)
    [FiniteDimensional F (D ⧸ eSub F K D E)]
    [FiniteDimensional F (h0 F K C)] :
    FiniteDimensional F (h0 F K D) := by
  let H0D : Submodule F D := h0InD F K D
  let H0E : Submodule F D := h0EInD F K D E
  letI : AddCommGroup ↥H0D := inferInstance
  letI : Module F ↥H0D := inferInstance
  let f : ↥H0D →ₗ[F] (D ⧸ eSub F K D E) :=
    (eSub F K D E).mkQ.comp H0D.subtype
  let KER : Submodule F ↥H0D := LinearMap.ker f
  let RAN : Submodule F (D ⧸ eSub F K D E) := LinearMap.range f
  have hker_le : KER ≤ H0E.submoduleOf H0D := by
    intro x hx
    have hx0 : f x = 0 := hx
    have hxE : ((h0InD F K D).subtype x : D) ∈ eSub F K D E := by
      apply (Submodule.Quotient.mk_eq_zero (eSub F K D E)).mp
      exact hx0
    have hxB : ((x : D) : K) ∈ B F K := (Submodule.mem_inf.mp x.2).1
    change ((x : D) : K) ∈ h0 F K E
    exact Submodule.mem_inf.mpr ⟨hxB, hxE⟩
  have h0E_le_C : h0 F K E ≤ h0 F K C := h0_mono F K hEC
  let gE : h0 F K E →ₗ[F] h0 F K C := Submodule.inclusion h0E_le_C
  haveI h0E_fin : FiniteDimensional F (h0 F K E) :=
    @FiniteDimensional.of_injective F (h0 F K E) _ _ _
      (h0 F K C) _ _ gE (Submodule.inclusion_injective h0E_le_C) inferInstance
  let eH0E : ↥H0E ≃ₗ[F] h0 F K E :=
    submoduleOfEquivOfLe (h0E_le_D F K hED)
  haveI hH0E_fin : FiniteDimensional F ↥H0E :=
    FiniteDimensional.of_injective eH0E.toLinearMap
      (show Function.Injective eH0E from eH0E.injective)
  let eH0Einside : ↥(H0E.submoduleOf H0D) ≃ₗ[F] ↥H0E :=
    submoduleOfEquivOfLe (h0EInD_le_h0InD F K hED)
  haveI hH0Einside_fin : FiniteDimensional F ↥(H0E.submoduleOf H0D) := by
    let f : ↥(H0E.submoduleOf H0D) →ₗ[F] ↥H0E := eH0Einside.toLinearMap
    exact @FiniteDimensional.of_injective F ↥(H0E.submoduleOf H0D) _ _ _
      ↥H0E _ _ f eH0Einside.injective hH0E_fin
  haveI hker_fin : FiniteDimensional F ↥KER := by
    have hsub : KER ≤ H0E.submoduleOf H0D := hker_le
    let g : ↥KER →ₗ[F] ↥(H0E.submoduleOf H0D) := Submodule.inclusion hsub
    exact FiniteDimensional.of_injective g
      (show Function.Injective g from Submodule.inclusion_injective hsub)
  haveI hrange_fin : FiniteDimensional F ↥RAN :=
    FiniteDimensional.of_injective RAN.subtype (Submodule.subtype_injective RAN)
  let ψ : (↥H0D ⧸ KER) ≃ₗ[F] ↥RAN := f.quotKerEquivRange
  haveI hquot_fin : Module.Finite F (↥H0D ⧸ KER) :=
    Module.Finite.of_surjective ψ.symm.toLinearMap ψ.symm.surjective
  haveI hdom_fin : Module.Finite F ↥H0D :=
    Module.Finite.of_submodule_quotient KER
  let eH0D : ↥H0D ≃ₗ[F] h0 F K D := submoduleOfEquivOfLe (h0_le_D F K D)
  exact Module.Finite.equiv eH0D

/-- 若 `D/E` 与 `H1(D)` 有限，则 `H1(E)` 有限。 -/
theorem finiteDimensional_H1_of_quotient
    {D E : Submodule F K} (hED : E ≤ D) (hDA : D ≤ A F K)
    [FiniteDimensional F (D ⧸ eSub F K D E)]
    [FiniteDimensional F (H1 F K D)] :
    FiniteDimensional F (H1 F K E) := by
  haveI himg : FiniteDimensional F (h1Image F K D E) := by
    let f : (D ⧸ eSub F K D E) →ₗ[F] h1Image F K D E :=
      quotientReplacementMap F K E hDA
    exact Module.Finite.of_surjective f (quotientReplacementMap_surjective F K E hDA)
  let e := h1QuotientEquiv F K D E hED
  haveI hquot : FiniteDimensional F (H1 F K E ⧸ h1Image F K D E) :=
    Module.Finite.equiv e.symm
  exact Module.Finite.of_submodule_quotient (h1Image F K D E)

#print axioms quotientSubmoduleMapEquiv
#print axioms finiteDimensional_h0_of_quotient
#print axioms finiteDimensional_H1_of_quotient

end TwoChartEulerReplacement

namespace TwoChartEulerFormula

open TwoChartEulerReplacement

/-- `E` 作为 `C` 的子模（`C` 是 `K` 的 `F`-子模）。 -/
noncomputable def eC : Submodule F ↥(twoChartC F K ι b0) :=
  Submodule.restrictScalars F (twoChartScaledBInfInC F K b0 bInf)

/-- `E` 作为 `B∞` 的 `F`-子模。 -/
noncomputable def eBInf : Submodule F (InfinityIntegers F K) :=
  Submodule.restrictScalars F (twoChartScaledBInfIdeal F K b0 bInf)

/-- `C/E` 与原来的 `A∞`-商有相同的 `F`-维数。 -/
theorem finrank_C_quotient_eC :
    Module.finrank F (↥(twoChartC F K ι b0) ⧸ eC F K b0 bInf) =
      degY F K (twoChartTransitionP F K ι b0 bInf).det := by
  exact (Submodule.Quotient.restrictScalarsEquiv F
    (twoChartScaledBInfInC F K b0 bInf)).finrank_eq.trans
      (twoChart_finrank_C_quotient_scaledBInf F K b0 bInf)

/-- `B∞/E` 的 `F`-维数为 `rN`。 -/
theorem finrank_BInf_quotient_eBInf :
    Module.finrank F (InfinityIntegers F K ⧸ eBInf F K b0 bInf) =
      Fintype.card ι * twoChartTransitionN F K ι b0 bInf := by
  exact (Submodule.Quotient.restrictScalarsEquiv F
    (twoChartScaledBInfIdeal F K b0 bInf)).finrank_eq.trans
      (twoChart_finrank_BInf_quotient_scaled F K b0 bInf)

/-- `C/E` 有限维，来自 `P.det ≠ 0` 与 Smith 标准形。 -/
theorem finiteDimensional_C_quotient_eC :
    FiniteDimensional F (↥(twoChartC F K ι b0) ⧸ eC F K b0 bInf) := by
  have hfin : FiniteDimensional F
      (twoChartC F K ι b0 ⧸ twoChartScaledBInfInC F K b0 bInf) :=
    infinity_quotient_finiteDimensional_of_det_ne_zero F K
      (twoChartCBasis F K b0)
      (twoChartScaledBInfElement F K b0 bInf)
      (twoChartTransitionP F K ι b0 bInf)
      (twoChartScaledBInfInC F K b0 bInf)
      rfl
      (twoChartCBasis_coordinates_scaledBInf F K b0 bInf)
      (twoChartTransition_detP_ne_zero F K b0 bInf)
  exact Module.Finite.equiv
    (Submodule.Quotient.restrictScalarsEquiv F
      (twoChartScaledBInfInC F K b0 bInf)).symm

/-- `B∞/E` 有限维，因为它是非零对角矩阵给出的格商。 -/
theorem finiteDimensional_BInf_quotient_eBInf :
    FiniteDimensional F (InfinityIntegers F K ⧸ eBInf F K b0 bInf) := by
  let T : Matrix ι ι ↥(infinityPolynomials F K) :=
    Matrix.diagonal (fun _ => infinityChartX F K ^ N)
  have hc : ∀ j, twoChartScaledBInfBasisElement F K b0 bInf j =
      ∑ i, T i j • bInf i := by
    intro j
    rw [Finset.sum_eq_single j]
    · simp [T, twoChartScaledBInfBasisElement]
    · intro i hi hij
      simp [T, hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hdet : T.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i hi =>
      pow_ne_zero N (infinityChartX_ne_zero F K))
  have hfin : FiniteDimensional F
      (InfinityIntegers F K ⧸ twoChartScaledBInfIdeal F K b0 bInf) :=
    infinity_quotient_finiteDimensional_of_det_ne_zero F K bInf
      (twoChartScaledBInfBasisElement F K b0 bInf) T
      (twoChartScaledBInfIdeal F K b0 bInf) rfl hc hdet
  exact Module.Finite.equiv
    (Submodule.Quotient.restrictScalarsEquiv F
      (twoChartScaledBInfIdeal F K b0 bInf)).symm

/-- `E≤B∞`。 -/
theorem scaledBInfF_le_BInf :
    twoChartScaledBInfF F K b0 bInf ≤ (twoChartBInf F K).toSubmodule := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
  exact y.2

/-- `E≤B01`。 -/
theorem scaledBInfF_le_B01 :
    twoChartScaledBInfF F K b0 bInf ≤ (twoChartB01 F K).toSubmodule :=
  (scaledBInfF_le_BInf F K b0 bInf).trans (twoChartBInf_le_B01 F K)

/-- `B∞≤B01`。 -/
theorem BInf_le_B01 : (twoChartBInf F K).toSubmodule ≤ (twoChartB01 F K).toSubmodule :=
  twoChartBInf_le_B01 F K

/-- `C_F≤B01`。 -/
theorem CF_le_B01 : twoChartCF F K ι b0 ≤ (twoChartB01 F K).toSubmodule :=
  twoChartCF_le_B01 F K ι b0

/-- `C/E` 在 `K`-子模模型中的维数。 -/
theorem finrank_CF_quotient_E :
    Module.finrank F (twoChartCF F K ι b0 ⧸
      eSub F K (twoChartCF F K ι b0) (twoChartScaledBInfF F K b0 bInf)) =
      degY F K (twoChartTransitionP F K ι b0 bInf).det := by
  have hrange : LinearMap.range ((twoChartC F K ι b0).subtype.restrictScalars F) =
      twoChartCF F K ι b0 := by
    exact Submodule.range_subtype (twoChartCF F K ι b0)
  have heq := quotientSubmoduleMapEquiv F K
    ((twoChartC F K ι b0).subtype.restrictScalars F)
    (Submodule.subtype_injective (twoChartC F K ι b0))
    (Submodule.restrictScalars F (twoChartScaledBInfInC F K b0 bInf))
    hrange
    (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      exact y.2)
  rw [twoChartScaledBInfF_eq_map_C]
  exact heq.finrank_eq.trans (finrank_C_quotient_eC F K b0 bInf)

/-- `B∞/E` 在 `K`-子模模型中的维数。 -/
theorem finrank_BInf_quotient_E :
    Module.finrank F ((twoChartBInf F K).toSubmodule ⧸
      eSub F K (twoChartBInf F K).toSubmodule (twoChartScaledBInfF F K b0 bInf)) =
      Fintype.card ι * N := by
  have hrange : LinearMap.range (twoChartBInfKMaps F K) =
      (twoChartBInf F K).toSubmodule := twoChartBInfKMaps_range F K
  have heq := quotientSubmoduleMapEquiv F K
    (twoChartBInfKMaps F K) (twoChartBInfKMaps_injective F K)
    (eBInf F K b0 bInf) hrange
    (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      exact y.2)
  exact heq.finrank_eq.trans (finrank_BInf_quotient_eBInf F K b0 bInf)

/-- `H0(C)` 有限维，因为它同构于 `ι→F`。 -/
theorem finiteDimensional_h0_CF :
    FiniteDimensional F (h0 F K (twoChartCF F K ι b0)) := by
  rw [twoChart_h0_C_eq]
  exact Module.Finite.equiv (twoChartIntersectionEquivFun F K ι b0).symm

/-- `C/E` 在 `K`-子模模型中有限维。 -/
theorem finiteDimensional_CF_quotient_E :
    FiniteDimensional F (twoChartCF F K ι b0 ⧸
      eSub F K (twoChartCF F K ι b0) (twoChartScaledBInfF F K b0 bInf)) := by
  have hrange : LinearMap.range ((twoChartC F K ι b0).subtype.restrictScalars F) =
      twoChartCF F K ι b0 := Submodule.range_subtype (twoChartCF F K ι b0)
  have heq := quotientSubmoduleMapEquiv F K
    ((twoChartC F K ι b0).subtype.restrictScalars F)
    (Submodule.subtype_injective (twoChartC F K ι b0))
    (Submodule.restrictScalars F (twoChartScaledBInfInC F K b0 bInf))
    hrange
    (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      exact y.2)
  haveI hC : FiniteDimensional F
      (↥(twoChartC F K ι b0) ⧸ Submodule.restrictScalars F
        (twoChartScaledBInfInC F K b0 bInf)) := by
    exact finiteDimensional_C_quotient_eC F K b0 bInf
  have hE := twoChartScaledBInfF_eq_map_C F K b0 bInf
  rw [hE]
  exact Module.Finite.equiv heq.symm

/-- `B∞/E` 在 `K`-子模模型中有限维。 -/
theorem finiteDimensional_BInf_quotient_E :
    FiniteDimensional F ((twoChartBInf F K).toSubmodule ⧸
      eSub F K (twoChartBInf F K).toSubmodule (twoChartScaledBInfF F K b0 bInf)) := by
  have hrange : LinearMap.range (twoChartBInfKMaps F K) =
      (twoChartBInf F K).toSubmodule := twoChartBInfKMaps_range F K
  have heq := quotientSubmoduleMapEquiv F K
    (twoChartBInfKMaps F K) (twoChartBInfKMaps_injective F K)
    (eBInf F K b0 bInf) hrange
    (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      exact y.2)
  haveI hB : FiniteDimensional F (InfinityIntegers F K ⧸ eBInf F K b0 bInf) :=
    finiteDimensional_BInf_quotient_eBInf F K b0 bInf
  exact Module.Finite.equiv heq.symm

/-- **两图 Euler 公式**：`χ(B∞)=r+rN−degY detP`。 -/
theorem chi_BInf_eq_card_add_mul_sub_degY_detP :
    chi F K (twoChartBInf F K).toSubmodule =
      (Fintype.card ι : ℤ) + (Fintype.card ι * N : ℤ) -
        (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) := by
  let C : Submodule F K := twoChartCF F K ι b0
  let D : Submodule F K := (twoChartBInf F K).toSubmodule
  let E : Submodule F K := twoChartScaledBInfF F K b0 bInf
  have hEC : E ≤ C := twoChartScaledBInfF_le_C F K b0 bInf
  have hED : E ≤ D := scaledBInfF_le_BInf F K b0 bInf
  have hCA : C ≤ A F K := CF_le_B01 F K b0
  have hDA : D ≤ A F K := BInf_le_B01 F K
  haveI h0C : FiniteDimensional F (h0 F K C) := finiteDimensional_h0_CF F K b0
  haveI hQC : FiniteDimensional F (C ⧸ eSub F K C E) :=
    finiteDimensional_CF_quotient_E F K b0 bInf
  haveI hQD : FiniteDimensional F (D ⧸ eSub F K D E) :=
    finiteDimensional_BInf_quotient_E F K b0 bInf
  have h0D : FiniteDimensional F (h0 F K D) :=
    finiteDimensional_h0_of_quotient F K hED hEC
  have h0E : FiniteDimensional F (h0 F K E) := by
    have hsub : h0 F K E ≤ h0 F K C := h0_mono F K hEC
    let g : h0 F K E →ₗ[F] h0 F K C := Submodule.inclusion hsub
    exact @FiniteDimensional.of_injective F (h0 F K E) _ _ _
      (h0 F K C) _ _ g (Submodule.inclusion_injective hsub) h0C
  letI := h0D
  letI := h0E
  haveI h1C : FiniteDimensional F (H1 F K C) := by
    haveI : Subsingleton (H1 F K C) := twoChart_H1_C_subsingleton F K b0
    infer_instance
  haveI h1E : FiniteDimensional F (H1 F K E) :=
    finiteDimensional_H1_of_quotient F K hEC hCA
  have hchiC := chi_sub_chi_eq_finrank_quotient F K hEC hCA
  have hchiD := chi_sub_chi_eq_finrank_quotient F K hED hDA
  have hdimC : (finrank F (C ⧸ eSub F K C E) : ℤ) =
      (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) := by
    exact_mod_cast finrank_CF_quotient_E F K b0 bInf
  have hdimD : (finrank F (D ⧸ eSub F K D E) : ℤ) =
      (Fintype.card ι * N : ℤ) := by
    exact_mod_cast finrank_BInf_quotient_E F K b0 bInf
  have hchiCval : chi F K C = Fintype.card ι := twoChart_chi_C F K b0
  rw [hdimC, hchiCval] at hchiC
  rw [hdimD] at hchiD
  linarith

/-- 原始 `twoChartChi` 与 `B∞`-Euler 特征一致。 -/
theorem twoChartChi_eq_chi_BInf :
    twoChartChi F K = chi F K (twoChartBInf F K).toSubmodule := rfl

/-- 以 `S=degY detP−rN` 表示的 Euler 公式：`χ=r−S`。 -/
theorem twoChartChi_eq_card_sub_smithSum
    (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
    (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))
    (S : ℤ) (hS : S = (degY F K (twoChartTransitionP F K ι b0 bInf).det : ℤ) -
      (Fintype.card ι * twoChartTransitionN F K ι b0 bInf : ℤ)) :
    twoChartChi F K = (Fintype.card ι : ℤ) - S := by
  rw [twoChartChi_eq_chi_BInf, chi_BInf_eq_card_add_mul_sub_degY_detP F K b0 bInf]
  rw [hS]
  ring

#print axioms chi_BInf_eq_card_add_mul_sub_degY_detP
#print axioms twoChartChi_eq_card_sub_smithSum

end TwoChartEulerFormula

end

end FormalDerivative
