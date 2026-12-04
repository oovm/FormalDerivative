import FormalDerivative.Algebra.FunctionFieldTwoChartEulerScaled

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

/-- `E≤D` 且 `D/E`、`H0(E)` 有限时，`H0(D)` 有限。
证明把 `H0(D)` 映入 `D/E`；像有限，核包含于 `H0(E)`。 -/
theorem finiteDimensional_h0_of_quotient
    {D E : Submodule F K} (hED : E ≤ D)
    [FiniteDimensional F (D ⧸ eSub F K D E)]
    [FiniteDimensional F (h0 F K E)] :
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

#print axioms quotientSubmoduleMapEquiv
#print axioms finiteDimensional_h0_of_quotient

end TwoChartEulerReplacement

end

end FormalDerivative
