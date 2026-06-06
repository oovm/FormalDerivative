import FormalDerivative.Algebra.FunctionFieldDiscriminant
import Mathlib.LinearAlgebra.FreeModule.Norm

/-!
# 有限自由多项式格的商维数与行列式次数

设 `A = F[X]`，`M` 是有限自由 `A`-模，`N ≤ M` 是由一组基向量经矩阵 `T`
嵌入的子格。若 `T.det ≠ 0`，则 `M ⧸ N` 的 `F`-维数等于 `T.det.natDegree`。
证明使用 Smith 标准形与 `Ideal.span {d}` 商的 `F`-维数为 `natDegree d`。

在函数域中，取 `M = 1ᵛ = 𝔇⁻¹`、`N = B`，即得
`finrank F (𝔇⁻¹ / B) = (discA).natDegree`，其中 `discA` 是任意 `A`-整基的
迹矩阵行列式。证明不使用幂基，也不除以扩张次数。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors Matrix
open Module Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

section General

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F[X] M] [Module F M]
  [IsScalarTower F F[X] M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Basis ι F[X] M) (c : ι → M) (T : Matrix ι ι F[X])

/-- 由 `T` 的列给出的线性映射。 -/
private def latticeMap : M →ₗ[F[X]] M :=
  Matrix.toLin b b T

private theorem latticeMap_basis (j : ι) : latticeMap b T (b j) = ∑ i, T i j • b i := by
  simp [latticeMap, Matrix.toLin_self]

private theorem latticeMap_range_eq_span (hT : ∀ j, c j = ∑ i, T i j • b i) :
    LinearMap.range (latticeMap b T) = Submodule.span F[X] (Set.range c) := by
  have hf : c = fun j => ∑ i, T i j • b i := funext hT
  rw [latticeMap, ← b.constr_range (S := F[X]) (f := c)]
  congr 1
  apply LinearMap.ext_on b.span_eq
  intro x hx
  obtain ⟨j, rfl⟩ := Set.mem_range.mp hx
  change latticeMap b T (b j) = (b.constr F[X]) c (b j)
  rw [latticeMap_basis, Module.Basis.constr_basis, hf]

private theorem latticeMap_injective (hdet : T.det ≠ 0) :
    Function.Injective (latticeMap b T) := by
  have hv : Function.Injective (Matrix.mulVec T) :=
    Matrix.mulVec_injective_of_det_ne_zero hdet
  intro x y hxy
  have hrepr : T.mulVec (b.repr x) = T.mulVec (b.repr y) := by
    have h := congrArg (fun z => (b.repr z : ι → F[X])) hxy
    change (b.repr (latticeMap b T x) : ι → F[X]) =
      (b.repr (latticeMap b T y) : ι → F[X]) at h
    rw [latticeMap, Matrix.repr_toLin, Matrix.repr_toLin] at h
    exact h
  have hrep := hv hrepr
  exact b.ext_elem fun i => congrFun hrep i

/-- 坐标矩阵为 `T` 的子格具有满 `A`-秩。 -/
private theorem lattice_finrank_eq (hdet : T.det ≠ 0) (N : Submodule F[X] M)
    (hN : N = LinearMap.range (latticeMap b T)) :
    Module.finrank F[X] N = Module.finrank F[X] M := by
  rw [hN, LinearMap.finrank_range_of_inj (latticeMap_injective b T hdet),
    Module.finrank_eq_card_basis b]

/-- 一般格指数公式。`c` 是 `N` 的生成族，`T` 的第 `j` 列是 `c j`
在基 `b` 下的坐标；不要求 `c` 另行给出基。 -/
theorem finrank_quotient_eq_natDegree_det
    (N : Submodule F[X] M) (hN : N = Submodule.span F[X] (Set.range c))
    (hc : ∀ j, c j = ∑ i, T i j • b i) (hdet : T.det ≠ 0) :
    Module.finrank F (M ⧸ N) = T.det.natDegree := by
  have hNrange : N = LinearMap.range (latticeMap b T) := by
    rw [hN, latticeMap_range_eq_span b c T hc]
  have hrank := lattice_finrank_eq b T hdet N hNrange
  classical
  have hfin (i : ι) : Module.Finite F
      (AdjoinRoot (Submodule.smithNormalFormCoeffs b hrank i)) :=
    PowerBasis.finite <| AdjoinRoot.powerBasis <|
      Submodule.smithNormalFormCoeffs_ne_zero b hrank i
  let hfin' (i : ι) : Module.Finite F
      (F[X] ⧸ Ideal.span ({Submodule.smithNormalFormCoeffs b hrank i} : Set F[X])) :=
    hfin i
  have hsum := Submodule.finrank_quotient_eq_sum F b hrank
  rw [hsum]
  have hdiag : ∀ i, Module.finrank F
      (F[X] ⧸ Ideal.span ({Submodule.smithNormalFormCoeffs b hrank i} : Set F[X])) =
      (Submodule.smithNormalFormCoeffs b hrank i).natDegree := by
    intro i
    let d := Submodule.smithNormalFormCoeffs b hrank i
    let pb := AdjoinRoot.powerBasis (Submodule.smithNormalFormCoeffs_ne_zero b hrank i)
    change Module.finrank F (AdjoinRoot d) = d.natDegree
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  simp_rw [hdiag]
  -- 行列式与 Smith 系数乘积相伴：两个自同态有相同的值域 `N`，
  -- 因而只相差一个定义域上的线性等价，其行列式是单位。
  have hassoc : Associated T.det (∏ i, Submodule.smithNormalFormCoeffs b hrank i) := by
    let d : ι → F[X] := Submodule.smithNormalFormCoeffs b hrank
    let b' : Basis ι F[X] M := Submodule.smithNormalFormTopBasis b hrank
    let ab' : Basis ι F[X] N := Submodule.smithNormalFormBotBasis b hrank
    let g : M →ₗ[F[X]] M := latticeMap b' (Matrix.diagonal d)
    have hd0 : ∀ i, d i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b hrank
    have hdetd : (Matrix.diagonal d).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hd0 i
    have hginj : Function.Injective g := latticeMap_injective b' (Matrix.diagonal d) hdetd
    have hg_basis (i : ι) : g (b' i) = (ab' i : M) := by
      rw [latticeMap_basis]
      simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      exact (Submodule.smithNormalFormBotBasis_def b hrank i).symm
    have hg_range : LinearMap.range g = N := by
      have hconstr : g = b'.constr F[X] (fun i => (ab' i : M)) := by
        apply LinearMap.ext_on b'.span_eq
        intro x hx
        obtain ⟨i, rfl⟩ := Set.mem_range.mp hx
        rw [Module.Basis.constr_basis, hg_basis]
      rw [hconstr, b'.constr_range]
      have hspan : Submodule.span F[X] (Set.range (fun i => (ab' i : M))) = N := by
        have hmap := congrArg (Submodule.map N.subtype) ab'.span_eq
        rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at hmap
        have hrange : Set.range (N.subtype ∘ ab') = Set.range (fun i => (ab' i : M)) := rfl
        rw [hrange] at hmap
        exact hmap
      exact hspan
    have hfinj : Function.Injective (latticeMap b T) := latticeMap_injective b T hdet
    let ef : M ≃ₗ[F[X]] N :=
      (LinearEquiv.ofInjective (latticeMap b T) hfinj).trans
        (LinearEquiv.ofEq _ _ hNrange.symm)
    let eg : M ≃ₗ[F[X]] N :=
      (LinearEquiv.ofInjective g hginj).trans (LinearEquiv.ofEq _ _ hg_range)
    let e : M ≃ₗ[F[X]] M := eg.trans ef.symm
    have hcomp : ∀ x, g x = latticeMap b T (e x) := by
      intro x
      have h := congrArg Subtype.val (ef.apply_symm_apply (eg x))
      exact h.symm
    have hassoc' := LinearMap.associated_det_of_eq_comp e g (latticeMap b T) hcomp
    change Associated (LinearMap.det g) (LinearMap.det (latticeMap b T)) at hassoc'
    have hdetg : LinearMap.det g = ∏ i, d i := by
      change LinearMap.det (Matrix.toLin b' b' (Matrix.diagonal d)) = ∏ i, d i
      rw [LinearMap.det_toLin, Matrix.det_diagonal]
    have hdetf : LinearMap.det (latticeMap b T) = T.det := by
      change LinearMap.det (Matrix.toLin b b T) = T.det
      rw [LinearMap.det_toLin]
    rw [hdetg, hdetf] at hassoc'
    exact hassoc'.symm
  rw [Polynomial.natDegree_eq_of_degree_eq
    (Polynomial.degree_eq_degree_of_associated hassoc)]
  rw [Polynomial.natDegree_prod _ _ (fun i _ =>
    Submodule.smithNormalFormCoeffs_ne_zero b hrank i)]

end General

section TraceDual

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 常数域经 `F → F[X] → K` 作用；Mathlib 未把这条塔注册为全局实例。 -/
noncomputable instance functionFieldPolynomialScalarTower :
    IsScalarTower F F[X] K := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [IsScalarTower.algebraMap_apply F F⟮X⟯ K c,
    IsScalarTower.algebraMap_apply F[X] F⟮X⟯ K (algebraMap F F[X] c),
    IsScalarTower.algebraMap_apply F F[X] F⟮X⟯ c]

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι F[X] (ringOfIntegers F K))

/-- `B` 的 `A`-基提升到 `K` 后得到的 `F(X)`-基。 -/
private noncomputable def integralFieldBasis : Module.Basis ι F⟮X⟯ K :=
  basisBase F K ι b

private theorem integralFieldBasis_apply (i : ι) :
    integralFieldBasis F K ι b i = (b i : K) :=
  basisBase_apply F K ι b i

/-- 迹对偶 `1ᵛ` 限制为 `A`-子模。 -/
noncomputable def traceDualA : Submodule F[X] K :=
  (Submodule.traceDual F[X] F⟮X⟯
    (1 : Submodule (ringOfIntegers F K) K)).restrictScalars F[X]

private theorem traceDualA_eq_span :
    traceDualA F K = Submodule.span F[X]
      (Set.range (integralFieldBasis F K ι b).traceDual) := by
  have hone : (1 : Submodule (ringOfIntegers F K) K).restrictScalars F[X] =
      Submodule.span F[X] (Set.range (fun i => (b i : K))) := by
    have hone' : (1 : Submodule (ringOfIntegers F K) K) =
        LinearMap.range (Algebra.linearMap (ringOfIntegers F K) K) :=
      Submodule.one_eq_range
    rw [hone']
    have hmap : LinearMap.range
        ((Algebra.linearMap (ringOfIntegers F K) K).restrictScalars F[X]) =
        Submodule.span F[X] (Set.range (fun i => (b i : K))) := by
      have hbspan : (⊤ : Submodule F[X] (ringOfIntegers F K)) =
          Submodule.span F[X] (Set.range b) := b.span_eq.symm
      rw [← Submodule.map_top ((Algebra.linearMap (ringOfIntegers F K) K).restrictScalars F[X]),
        hbspan, Submodule.map_span]
      congr 1
      ext x
      constructor
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨b i, ⟨i, rfl⟩, rfl⟩
    exact hmap
  have hrange : Set.range (fun i => (b i : K)) =
      Set.range (integralFieldBasis F K ι b) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, integralFieldBasis_apply F K ι b i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (integralFieldBasis_apply F K ι b i).symm⟩
  have hb : (1 : Submodule (ringOfIntegers F K) K).restrictScalars F[X] =
      Submodule.span F[X] (Set.range (integralFieldBasis F K ι b)) := by
    rw [hone, hrange]
  exact Submodule.traceDual_span_of_basis F[X]
    (1 : Submodule (ringOfIntegers F K) K) (integralFieldBasis F K ι b) hb

/-- 迹对偶格中的元素，附带其属于 `𝔇⁻¹ = 1ᵛ` 的证明。 -/
private noncomputable def traceDualElement (j : ι) : traceDualA F K :=
  ⟨(integralFieldBasis F K ι b).traceDual j, by
    rw [traceDualA_eq_span F K ι b]
    exact Submodule.subset_span (Set.mem_range_self j)⟩

private theorem traceDualElement_val (j : ι) :
    (traceDualElement F K ι b j : K) = (integralFieldBasis F K ι b).traceDual j := rfl

/-- 迹对偶格的 `A`-基。 -/
private noncomputable def traceDualBasis : Basis ι F[X] (traceDualA F K) := by
  apply Basis.mk (v := traceDualElement F K ι b)
  · -- 在 `K` 上线性无关，沿单射 `traceDualA → K` 得到 `A`-线性无关。
    have hli : LinearIndependent F[X] (fun j => (traceDualElement F K ι b j : K)) :=
      (integralFieldBasis F K ι b).traceDual.linearIndependent.restrict_scalars'
        (R := F[X])
    exact LinearIndependent.of_comp (traceDualA F K).subtype hli
  · have hspan : Submodule.span F[X]
        (Set.range (fun j => (traceDualElement F K ι b j : K))) = traceDualA F K := by
      have hrange : Set.range (fun j => (traceDualElement F K ι b j : K)) =
          Set.range (integralFieldBasis F K ι b).traceDual := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j, traceDualElement_val F K ι b j⟩
        · rintro ⟨j, rfl⟩
          exact ⟨j, (traceDualElement_val F K ι b j).symm⟩
      rw [hrange, traceDualA_eq_span F K ι b]
    have ht := (Submodule.span_range_subtype_eq_top_iff (traceDualA F K)
      (fun j => (traceDualElement F K ι b j).property)).mpr hspan
    exact top_le_iff.mpr ht

private theorem coe_b_mem_traceDualA (y : ringOfIntegers F K) :
    (y : K) ∈ traceDualA F K := by
  exact Submodule.one_le_traceDual_one
    (Submodule.mem_one.mpr ⟨y, rfl⟩)

/-- 整元素在迹对偶格中的嵌入。 -/
private def bInTraceDual (y : ringOfIntegers F K) : traceDualA F K :=
  ⟨(y : K), coe_b_mem_traceDualA F K y⟩

private theorem traceDualBasis_apply (j : ι) :
    traceDualBasis F K ι b j = traceDualElement F K ι b j :=
  Basis.mk_apply _ _ j

/-- `e_j` 在迹对偶基下的坐标就是迹矩阵的第 `j` 列。 -/
private theorem traceDualBasis_repr_b_val (j i : ι) :
    (traceDualBasis F K ι b).repr (bInTraceDual F K (b j)) i =
      traceCoeff F K ι b j i := by
  classical
  let z := bInTraceDual F K (b j)
  let c : ι → F[X] := (traceDualBasis F K ι b).repr z
  let db := (integralFieldBasis F K ι b).traceDual
  have hzsum : z = ∑ k, c k • traceDualBasis F K ι b k :=
    (traceDualBasis F K ι b).sum_repr z |>.symm
  have hzK : (b j : K) = ∑ k, algebraMap F[X] F⟮X⟯ (c k) • db k := by
    have h := congrArg Subtype.val hzsum
    calc
      (b j : K) = Subtype.val z := rfl
      _ = Subtype.val (∑ k, c k • traceDualBasis F K ι b k) := h
      _ = ∑ k, Subtype.val (c k • traceDualBasis F K ι b k) := by
        exact map_sum (traceDualA F K).subtype _ Finset.univ
      _ = ∑ k, c k • (traceDualBasis F K ι b k : K) := by
        exact Finset.sum_congr rfl (fun k _ =>
          Submodule.coe_smul_of_tower (S := F[X]) (c k) (traceDualBasis F K ι b k))
      _ = ∑ k, algebraMap F[X] F⟮X⟯ (c k) • db k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [traceDualBasis_apply, traceDualElement_val,
          IsScalarTower.algebraMap_smul F⟮X⟯]
  have hcoord : db.repr (b j : K) = fun k => algebraMap F[X] F⟮X⟯ (c k) := by
    rw [hzK]
    exact Basis.repr_sum_self db (fun k => algebraMap F[X] F⟮X⟯ (c k))
  have hK : db.repr (b j : K) i =
      algebraMap F[X] F⟮X⟯ (traceCoeff F K ι b j i) := by
    rw [Module.Basis.traceDual_repr_apply]
    rw [show (integralFieldBasis F K ι b) i = (b i : K) from
      integralFieldBasis_apply F K ι b i]
    change Algebra.traceForm F⟮X⟯ K (b j : K) (b i : K) = _
    rw [Algebra.traceForm_apply]
    exact (traceCoeff_spec F K ι b j i).symm
  have hmap : algebraMap F[X] F⟮X⟯ (c i) =
      algebraMap F[X] F⟮X⟯ (traceCoeff F K ι b j i) := by
    rw [← congrFun hcoord i, hK]
  exact IsFractionRing.injective F[X] F⟮X⟯ hmap

/-- `B` 嵌入迹对偶格后形成的 `A`-子模。 -/
noncomputable def integralInTraceDual : Submodule F[X] (traceDualA F K) :=
  ((1 : Submodule (ringOfIntegers F K) K).restrictScalars F[X]).comap
    (traceDualA F K).subtype

private theorem integralInTraceDual_eq_span :
    integralInTraceDual F K =
      Submodule.span F[X] (Set.range (fun j => bInTraceDual F K (b j))) := by
  apply le_antisymm
  · intro z hz
    rw [integralInTraceDual, Submodule.mem_comap] at hz
    obtain ⟨y, hy⟩ := Submodule.mem_one.mp hz
    have hzy : z = bInTraceDual F K y := Subtype.coe_injective hy.symm
    rw [hzy]
    have hsum : y = ∑ j, b.repr y j • b j := (b.sum_repr y).symm
    have hlin : bInTraceDual F K y =
        ∑ j, b.repr y j • bInTraceDual F K (b j) := by
      apply Subtype.coe_injective
      change (traceDualA F K).subtype (bInTraceDual F K y) =
        (traceDualA F K).subtype
          (∑ j, b.repr y j • bInTraceDual F K (b j))
      rw [map_sum (traceDualA F K).subtype _ Finset.univ]
      change (y : K) = ∑ j, (((b.repr y j • bInTraceDual F K (b j)) :
        traceDualA F K) : K)
      simp_rw [Submodule.coe_smul_of_tower]
      let p : ι → F[X] := fun j => b.repr y j
      calc
        (y : K) = ((∑ j, p j • b j : ringOfIntegers F K) : K) := congrArg _ hsum
        _ = ∑ j, algebraMap F[X] F⟮X⟯ (p j) • (b j : K) :=
          coe_sum_expansion F K ι b p
        _ = ∑ j, p j • (b j : K) := by
          exact Finset.sum_congr rfl (fun j _ =>
            IsScalarTower.algebraMap_smul F⟮X⟯ (p j) (b j : K))
    rw [hlin]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j)))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change bInTraceDual F K (b j) ∈ integralInTraceDual F K
    rw [integralInTraceDual, Submodule.mem_comap]
    exact Submodule.mem_one.mpr ⟨b j, rfl⟩

/-- **迹对偶格的格指数**：`D_A / B` 的 `F`-维数等于 `discA` 的次数。

这里 `D_A = (1ᵛ).restrictScalars F[X] = 𝔇⁻¹`，而分母是 `B` 在其中的像。
不使用幂基，也不除以扩张次数。 -/
theorem finrank_traceDual_quotient_eq_natDegree_discA :
    Module.finrank F (traceDualA F K ⧸ integralInTraceDual F K) =
      (discA F K ι b).natDegree := by
  classical
  have hc : ∀ j, bInTraceDual F K (b j) =
      ∑ i, traceCoeff F K ι b j i • traceDualBasis F K ι b i := by
    intro j
    exact (traceDualBasis F K ι b).sum_repr (bInTraceDual F K (b j)) |>.symm.trans
      (Finset.sum_congr rfl (fun i _ => by
        rw [traceDualBasis_repr_b_val F K ι b j i]))
  have hdet : (traceMatrixPoly F K ι b).det ≠ 0 := discA_ne_zero F K ι b
  have hmain := finrank_quotient_eq_natDegree_det (F := F)
    (b := traceDualBasis F K ι b)
    (c := fun j => bInTraceDual F K (b j))
    (T := (traceMatrixPoly F K ι b)ᵀ)
    (N := integralInTraceDual F K)
    (hN := integralInTraceDual_eq_span F K ι b)
    (hc := by
      intro j
      rw [hc j]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.transpose_apply]
      rfl)
    (hdet := by
      rw [Matrix.det_transpose]
      exact hdet)
  rw [hmain, Matrix.det_transpose, discA]

/-- `𝔇⁻¹` 作为 `K` 的 `A`-子模。 -/
noncomputable def differentInverseA : Submodule F[X] K :=
  ((((differentIdeal F[X] (ringOfIntegers F K) :
    FractionalIdeal (ringOfIntegers F K)⁰ K))⁻¹ :
      FractionalIdeal (ringOfIntegers F K)⁰ K) :
        Submodule (ringOfIntegers F K) K).restrictScalars F[X]

/-- `B` 在 `𝔇⁻¹` 中作为 `A`-子模的嵌入。 -/
noncomputable def integralInDifferentInverse :
    Submodule F[X] (differentInverseA F K) :=
  ((1 : Submodule (ringOfIntegers F K) K).restrictScalars F[X]).comap
    (differentInverseA F K).subtype

/-- **`𝔇⁻¹/B` 的维数等于判别式次数**。这是
`finrank_traceDual_quotient_eq_natDegree_discA` 沿 `𝔇⁻¹ = 1ᵛ` 的改写。 -/
theorem finrank_differentInverse_quotient_eq_natDegree_discA :
    Module.finrank F (differentInverseA F K ⧸ integralInDifferentInverse F K) =
      (discA F K ι b).natDegree := by
  have hD : (((differentIdeal F[X] (ringOfIntegers F K) :
      FractionalIdeal (ringOfIntegers F K)⁰ K)⁻¹ :
        FractionalIdeal (ringOfIntegers F K)⁰ K) :
          Submodule (ringOfIntegers F K) K) =
      Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K) := by
    rw [← dual_one_eq_differentIdeal_inv F K]
    exact FractionalIdeal.coeToSubmodule_dual_one F[X] F⟮X⟯ K (ringOfIntegers F K)
  have hDA : differentInverseA F K = traceDualA F K := by
    exact congrArg (fun p : Submodule (ringOfIntegers F K) K => p.restrictScalars F[X]) hD
  let e : differentInverseA F K ≃ₗ[F[X]] traceDualA F K :=
    LinearEquiv.ofEq _ _ hDA
  have hmap : Submodule.map (e : differentInverseA F K →ₗ[F[X]] traceDualA F K)
      (integralInDifferentInverse F K) = integralInTraceDual F K := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ((e x : traceDualA F K) : K) ∈
        (1 : Submodule (ringOfIntegers F K) K).restrictScalars F[X]
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change ((e.symm y : differentInverseA F K) : K) ∈
        (1 : Submodule (ringOfIntegers F K) K).restrictScalars F[X]
      exact hy
  let qe := Submodule.Quotient.equiv (integralInDifferentInverse F K)
    (integralInTraceDual F K) e hmap
  have hfin := (qe.restrictScalars F).finrank_eq
  rw [hfin]
  exact finrank_traceDual_quotient_eq_natDegree_discA F K ι b

end TraceDual

end

end FormalDerivative
