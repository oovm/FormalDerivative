import FormalDerivative.Algebra.FunctionFieldTwoChartEulerBase
import FormalDerivative.Algebra.FunctionFieldTwoChartTraceChange
import FormalDerivative.Algebra.FunctionFieldTransitionDet
import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree

/-!
# 缩放无穷格的商维数

令 `N=twoChartTransitionN`、`Y=X⁻¹`、`E=Y^N B∞`。本文件把 `E` 写成 `C` 中
由过渡矩阵 `P` 的列张成的子格，并计算 `B∞/E` 的维数为 `rN`，以及 `C/E` 的
维数为 `degY detP`。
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

local instance twoChartScaledPolynomialTower :
    IsScalarTower F (InfinityPolynomialRing F K) (InfinityIntegerRing F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance twoChartScaledIntegersKTower :
    IsScalarTower F (InfinityIntegerRing F K) K := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [show algebraMap F (InfinityIntegerRing F K) c =
      algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K)
        (algebraMap F (InfinityPolynomialRing F K) c) from rfl,
    ← IsScalarTower.algebraMap_apply (InfinityPolynomialRing F K)
      (InfinityIntegerRing F K) K,
    ← IsScalarTower.algebraMap_apply F (InfinityPolynomialRing F K) K c]

local notation "N" => twoChartTransitionN F K ι b0 bInf
local notation "P" => twoChartTransitionP F K ι b0 bInf
local notation "Y" => infinityChartX F K

/-- `Y^N` 在 `K` 中的作用就是乘以 `X⁻¹^N`。 -/
theorem twoChartY_pow_algebraMap_eq (n : ℕ) :
    algebraMap ↥(infinityPolynomials F K) K (Y ^ n) = functionFieldXInv F K ^ n := by
  rw [map_pow]
  congr 1
  exact (twoChart_infinityPolynomialsAlgEquiv_apply_coe F K Polynomial.X).trans
    (Polynomial.aeval_X (functionFieldXInv F K))

/-- `Y^N` 作为 `↥(infinityPolynomials F K)` 的非零元。 -/
theorem twoChartY_pow_ne_zero (n : ℕ) : Y ^ n ≠ 0 :=
  pow_ne_zero n (infinityChartX_ne_zero F K)

/-- 由 `b0 i` 的 subtype 组成的 `C` 的生成族。 -/
def twoChartCBasisElement (i : ι) : twoChartC F K ι b0 :=
  ⟨(b0 i : K), twoChartBasis_mem_C F K ι b0 i⟩

@[simp]
theorem twoChartCBasisElement_val (i : ι) :
    (twoChartCBasisElement F K b0 i : K) = (b0 i : K) := rfl

/-- `b0` 在 `A∞` 上线性无关：把每个 `A∞` 系数写成 `p_i(Y)`，
再经 `Y=X⁻¹` 的求值转回 `F(X)` 系数。 -/
theorem twoChart_b0_linearIndependent_Ainf :
    LinearIndependent ↥(infinityPolynomials F K) (fun i => (b0 i : K)) := by
  have hFX : LinearIndependent F⟮X⟯ (fun i => (b0 i : K)) :=
    basisBase_linearIndependent F K ι b0
  rw [linearIndependent_iff'] at hFX
  rw [linearIndependent_iff']
  intro s g hg i hi
  let p : ι → F[X] := fun j => (infinityPolynomialsAlgEquiv F K).symm (g j)
  let q : ι → F⟮X⟯ := fun j => Polynomial.aeval (RatFunc.X⁻¹ : F⟮X⟯) (p j)
  have hcoeff : ∀ j, algebraMap F⟮X⟯ K (q j) =
      algebraMap ↥(infinityPolynomials F K) K (g j) := by
    intro j
    have hmap : algebraMap F⟮X⟯ K (q j) =
        Polynomial.aeval (functionFieldXInv F K) (p j) := by
      have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F F⟮X⟯ K)
        (RatFunc.X⁻¹ : F⟮X⟯) (p j)
      have hXinv : (IsScalarTower.toAlgHom F F⟮X⟯ K) RatFunc.X⁻¹ =
          functionFieldXInv F K := by
        exact (functionFieldXInv_eq F K).symm
      rw [hXinv] at h
      exact h.symm
    rw [hmap]
    have heval := twoChart_infinityPolynomialsAlgEquiv_apply_coe F K (p j)
    rw [show infinityPolynomialsAlgEquiv F K (p j) = g j from
      AlgEquiv.apply_symm_apply _ _] at heval
    exact heval.symm
  have hg' : ∑ j ∈ s, algebraMap ↥(infinityPolynomials F K) K (g j) * (b0 j : K) = 0 := by
    simpa only [Algebra.smul_def] using hg
  have hgK : ∑ j ∈ s, q j • (b0 j : K) = 0 := by
    calc
      ∑ j ∈ s, q j • (b0 j : K) =
          ∑ j ∈ s, algebraMap F⟮X⟯ K (q j) * (b0 j : K) := by
        apply Finset.sum_congr rfl; intro j hj; rw [Algebra.smul_def]
      _ = ∑ j ∈ s, algebraMap ↥(infinityPolynomials F K) K (g j) * (b0 j : K) := by
        apply Finset.sum_congr rfl; intro j hj; rw [hcoeff j]
      _ = 0 := hg'
  have hzero := hFX s q hgK i hi
  have hpi : p i = 0 := by
    have hqi : q i = 0 := hzero
    have hinj : Function.Injective (Polynomial.aeval (RatFunc.X⁻¹ : F⟮X⟯)) :=
      transcendental_iff_injective.mp (transcendental_X_inv F)
    exact hinj (by simpa [q] using hqi)
  have hgi : g i = 0 := by
    rw [← AlgEquiv.apply_symm_apply (infinityPolynomialsAlgEquiv F K) (g i)]
    change infinityPolynomialsAlgEquiv F K (p i) = 0
    rw [hpi, map_zero]
  exact hgi

/-- `C` 的 `A∞`-基，元素为 `b0_i` 的 subtype。 -/
noncomputable def twoChartCBasis :
    Module.Basis ι ↥(infinityPolynomials F K) (twoChartC F K ι b0) := by
  apply Module.Basis.mk (v := twoChartCBasisElement F K b0)
  · exact LinearIndependent.of_comp (twoChartC F K ι b0).subtype
      (twoChart_b0_linearIndependent_Ainf F K b0)
  · have hspan : Submodule.span ↥(infinityPolynomials F K)
        (Set.range (twoChartCBasisElement F K b0)) = ⊤ := by
      apply Submodule.map_injective_of_injective (f := (twoChartC F K ι b0).subtype)
        (Submodule.subtype_injective _)
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top]
      have hrange : Set.range ((twoChartC F K ι b0).subtype ∘
          twoChartCBasisElement F K b0) = Set.range (fun i => (b0 i : K)) := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
      rw [hrange]
      have hrangeSub : (twoChartC F K ι b0).subtype.range = twoChartC F K ι b0 := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩; exact y.2
        · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
      rw [hrangeSub]
      rfl
    rw [hspan]

#print axioms twoChart_b0_linearIndependent_Ainf

@[simp]
theorem twoChartCBasis_apply (i : ι) :
    twoChartCBasis F K b0 i = twoChartCBasisElement F K b0 i :=
  Basis.mk_apply _ _ i

/-- `Y^N bInf_j` 作为 `C` 的元素。 -/
noncomputable def twoChartScaledBInfElement (j : ι) : twoChartC F K ι b0 :=
  ⟨Y ^ N • (bInf j : K), by
    rw [Algebra.smul_def, twoChartY_pow_algebraMap_eq]
    exact powY_twoChartBInf_basis_mem_C F K ι b0 bInf j⟩

@[simp]
theorem twoChartScaledBInfElement_val (j : ι) :
    (twoChartScaledBInfElement F K b0 bInf j : K) = Y ^ N • (bInf j : K) := rfl

/-- `E = span_A∞ {Y^N bInf_j}`，看作 `C` 的 `A∞`-子模。 -/
noncomputable def twoChartScaledBInfInC :
    Submodule ↥(infinityPolynomials F K) (twoChartC F K ι b0) :=
  Submodule.span ↥(infinityPolynomials F K)
    (Set.range (twoChartScaledBInfElement F K b0 bInf))

/-- `P` 的列给出 `Y^N bInf_j` 在 `twoChartCBasis` 下的坐标。 -/
theorem twoChartCBasis_coordinates_scaledBInf (j : ι) :
    twoChartScaledBInfElement F K b0 bInf j =
      ∑ i, P i j • twoChartCBasis F K b0 i := by
  apply Subtype.ext
  change Y ^ N • (bInf j : K) =
    (∑ i, P i j • twoChartCBasis F K b0 i : twoChartC F K ι b0)
  simp only [Submodule.coe_sum, Submodule.coe_smul, twoChartCBasis_apply,
    twoChartCBasisElement_val, Algebra.smul_def]
  rw [twoChartY_pow_algebraMap_eq]
  exact (twoChartTransitionP_column_K F K ι b0 bInf j).symm

/-- `finrank_F (C/E) = degY detP`。 -/
theorem twoChart_finrank_C_quotient_scaledBInf :
    Module.finrank F (twoChartC F K ι b0 ⧸ twoChartScaledBInfInC F K b0 bInf) =
      degY F K (twoChartTransitionP F K ι b0 bInf).det := by
  exact infinity_finrank_quotient_eq_degY_det F K
    (twoChartCBasis F K b0)
    (twoChartScaledBInfElement F K b0 bInf)
    (twoChartTransitionP F K ι b0 bInf)
    (twoChartScaledBInfInC F K b0 bInf)
    rfl
    (twoChartCBasis_coordinates_scaledBInf F K b0 bInf)
    (twoChartTransition_detP_ne_zero F K b0 bInf)

/-- `Y^N • bInf_j` 作为 `B∞` 的元素。 -/
noncomputable def twoChartScaledBInfBasisElement (j : ι) : InfinityIntegers F K :=
  infinityChartX F K ^ N • bInf j

/-- `Y^N B∞` 作为 `B∞` 的 `A∞`-子模。 -/
noncomputable def twoChartScaledBInfIdeal :
    Submodule ↥(infinityPolynomials F K) (InfinityIntegers F K) :=
  Submodule.span ↥(infinityPolynomials F K)
    (Set.range (twoChartScaledBInfBasisElement F K b0 bInf))

/-- `finrank F (B∞/Y^N B∞)=rN`。 -/
theorem twoChart_finrank_BInf_quotient_scaled :
    Module.finrank F (InfinityIntegers F K ⧸ twoChartScaledBInfIdeal F K b0 bInf) =
      Fintype.card ι * N := by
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
  have hmain := infinity_finrank_quotient_eq_degY_det F K bInf
    (twoChartScaledBInfBasisElement F K b0 bInf) T
    (twoChartScaledBInfIdeal F K b0 bInf) rfl hc hdet
  rw [hmain]
  rw [show T.det = infinityChartX F K ^ (N * Fintype.card ι) by
    rw [Matrix.det_diagonal]
    simp only [Finset.prod_const, Finset.card_univ]
    rw [← pow_mul]]
  rw [degY_pow]
  have hY : degY F K (infinityChartX F K) = 1 := by
    unfold degY infinityChartX; simp
  rw [hY]
  ring

#print axioms twoChart_finrank_C_quotient_scaledBInf
#print axioms twoChart_finrank_BInf_quotient_scaled

end

end FormalDerivative
