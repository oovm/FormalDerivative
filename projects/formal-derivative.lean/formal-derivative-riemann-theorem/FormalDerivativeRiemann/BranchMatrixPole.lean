import FormalDerivativeRiemann.ProjectionFamilyPole

/-!
# 分支的乘法矩阵极点过滤

ρ 只需对 F(X) 线性。把 y 送到乘以 ρ(y) 的矩阵，使乘积预算严格相加；
最后把矩阵作用于单位元取回坐标，维数只按基的长度计。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative PowerSeries Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable (F : Type*) {K R ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  [CommRing R] [Algebra K R] [Fintype ι] [DecidableEq ι]

theorem finite_section_budget {κ : Type*} [Fintype κ] (a : κ → K) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ i, a i ∈ trueRiemannRochSpace F K D := by
  choose D hd h using fun i => exists_section_budget F (a i)
  refine ⟨∑ i, D i, sum_nonneg (fun i _ => hd i), fun i => ?_⟩
  exact trueSection_mono F (single_le_sum (f := D) (fun j _ => hd j) (mem_univ i)) (h i)

/-- 矩阵的指标仅用于估计极点。无须为每个矩阵元素各施加一个消失条件。 -/
noncomputable def matrixPoleFiltration (M : K →+* Matrix ι ι K) :
    PoleFiltration F (K := K) where
  level D :=
    { carrier := {x | ∀ i j, M x i j ∈ trueRiemannRochSpace F K D}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy i j
        rw [map_add, Matrix.add_apply]
        exact Submodule.add_mem _ (hx i j) (hy i j)
      neg_mem' := by
        intro x hx i j
        rw [map_neg, Matrix.neg_apply]
        exact Submodule.neg_mem _ (hx i j) }
  mono := by
    intro D E h x hx i j
    exact trueSection_mono F h (hx i j)
  mul := by
    intro D E x y hx hy i j
    rw [map_mul, Matrix.mul_apply]
    apply Submodule.sum_mem
    intro k _
    exact (sectionFiltration F).mul (D := D) (E := E)
      (x := M x i k) (y := M y k j) (hx i k) (hy k j)
  one := by
    intro i j
    rw [map_one, Matrix.one_apply]
    split
    · exact (sectionFiltration F).one
    · exact Submodule.zero_mem _
  covers := by
    intro x
    obtain ⟨D, hd, h⟩ := finite_section_budget F (fun ij : ι × ι => M x ij.1 ij.2)
    exact ⟨D, hd, fun i j => h (i,j)⟩

variable (B : Module.Basis ι K R) (ρ : K →+* R)

/-- 在原函数域上拉回矩阵过滤。即使剩余环为零环也可使用。 -/
noncomputable def branchPoleFiltration : PoleFiltration F (K := K) :=
  matrixPoleFiltration F ((Algebra.leftMulMatrix B).toRingHom.comp ρ)

theorem branch_scalar_section {x : K} {E : Place F K →₀ ℤ}
    (hρ : ρ x = algebraMap K R x) (hx : x ∈ trueRiemannRochSpace F K E) :
    x ∈ (branchPoleFiltration F B ρ).level E := by
  intro i j
  change (Algebra.leftMulMatrix B (ρ x)) i j ∈ trueRiemannRochSpace F K E
  rw [hρ, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split <;> simp [hx]

/-- 从所有乘法矩阵界恢复 d-1 个坐标。作用于单位元只用一次固定预算。 -/
theorem branch_coordinate_budget :
    ∃ A : Place F K →₀ ℤ, 0 ≤ A ∧ ∀ (D : Place F K →₀ ℤ) (y : K),
      y ∈ (branchPoleFiltration F B ρ).level D →
        ∀ i, B.repr (ρ y) i ∈ trueRiemannRochSpace F K (D+A) := by
  obtain ⟨A, ha, hone⟩ := finite_section_budget F (fun i => B.repr (1 : R) i)
  refine ⟨A, ha, fun D y hy i => ?_⟩
  have e := congrFun (Algebra.leftMulMatrix_mulVec_repr B (ρ y) 1) i
  rw [mul_one] at e
  rw [← e, Matrix.mulVec, dotProduct]
  apply Submodule.sum_mem
  intro j _
  exact (sectionFiltration F).mul (D := D) (E := A)
    (x := Algebra.leftMulMatrix B (ρ y) i j) (y := B.repr 1 j) (hy i j) (hone j)

end FormalDerivativeRiemann.GeneralFunctionField
