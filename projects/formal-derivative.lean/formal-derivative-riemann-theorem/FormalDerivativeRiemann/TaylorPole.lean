import FormalDerivativeRiemann.FilteredTaylor

/-!
# 可分代数展开的线性极点预算

用真实位置上的 L(nD) 作过滤。平移到零常数项之后，每个非线性项至少
含两个正阶因子；这节省的一份预算正好支付一次固定系数的极点。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {K}

theorem trueSection_mono {D E : Place F K →₀ ℤ} (h : D ≤ E) :
    trueRiemannRochSpace F K D ≤ trueRiemannRochSpace F K E := by
  intro x hx
  by_cases h0 : x = 0
  · subst x; exact Submodule.zero_mem _
  exact (mem_trueRiemannRochSpace_iff F K h0).mpr fun P =>
    le_trans ((mem_trueRiemannRochSpace_iff F K h0).mp hx P) (add_le_add_left (h P) _)

/-- 单个固定函数只需一次固定的有效除子。 -/
theorem exists_section_budget (x : K) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ x ∈ trueRiemannRochSpace F K D := by
  let D := trueDivisorFinsupp F K x
  refine ⟨-D ⊔ 0, le_sup_right, ?_⟩
  by_cases hx : x = 0
  · rw [hx]; exact Submodule.zero_mem _
  apply (mem_trueRiemannRochSpace_iff F K hx).mpr
  intro P
  have h : -D ≤ -D ⊔ 0 := le_sup_left
  exact neg_le_iff_add_nonneg.mp (show -D P ≤ (-D ⊔ 0) P from h P)

/-- 第一因子上的真实位置过滤。 -/
noncomputable def sectionFiltration : PoleFiltration F (K := K) where
  level D := (trueRiemannRochSpace F K D).toAddSubgroup
  mono h := trueSection_mono F h
  mul := by
    intro D E x y hx hy
    change x ∈ trueRiemannRochSpace F K D at hx
    change y ∈ trueRiemannRochSpace F K E at hy
    change x*y ∈ trueRiemannRochSpace F K (D+E)
    simpa only [pow_one, one_smul] using graphTerm_mem F K hx hy (Q := 1) Nat.zero_lt_one
  one := by
    apply (mem_trueRiemannRochSpace_iff F K one_ne_zero).mpr
    have h := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
    rw [map_one] at h
    simp [h]
  covers := exists_section_budget F

open PowerSeries

abbrev LinearTaylorPoles (f : PowerSeries K) : Prop := (sectionFiltration F).Bounded f

theorem linearTaylorPoles_C (x : K) : LinearTaylorPoles F (C x) :=
  (sectionFiltration F).bounded_C x

theorem linearTaylorPoles_X : LinearTaylorPoles F (X : PowerSeries K) :=
  (sectionFiltration F).bounded_X

variable {F} {f g : PowerSeries K}

theorem LinearTaylorPoles.add (hf : LinearTaylorPoles F f) (hg : LinearTaylorPoles F g) :
    LinearTaylorPoles F (f+g) :=
  PoleFiltration.Bounded.add (P := sectionFiltration F) hf hg

theorem LinearTaylorPoles.mul (hf : LinearTaylorPoles F f) (hg : LinearTaylorPoles F g) :
    LinearTaylorPoles F (f*g) :=
  PoleFiltration.Bounded.mul (P := sectionFiltration F) hf hg

theorem LinearTaylorPoles.neg (hf : LinearTaylorPoles F f) : LinearTaylorPoles F (-f) :=
  PoleFiltration.Bounded.neg (P := sectionFiltration F) hf

theorem LinearTaylorPoles.pow (hf : LinearTaylorPoles F f) (i : ℕ) :
    LinearTaylorPoles F (f^i) :=
  PoleFiltration.Bounded.pow (P := sectionFiltration F) hf i

theorem linearTaylorPoles_of_fixed_point (p : (PowerSeries K)[X])
    (hp : ∀ i, LinearTaylorPoles F (p.coeff i)) (h₁ : constantCoeff (p.coeff 1) = 0)
    (hf : constantCoeff f = 0) (he : p.eval f = f) : LinearTaylorPoles F f :=
  PoleFiltration.bounded_of_fixed_point (P := sectionFiltration F) p hp h₁ hf he

theorem linearTaylorPoles_of_simple_root (p : (PowerSeries K)[X])
    (hp : ∀ i, LinearTaylorPoles F (p.coeff i)) (he : p.eval f = 0)
    (hd : constantCoeff ((Polynomial.derivative p).eval f) ≠ 0) :
    LinearTaylorPoles F f :=
  PoleFiltration.bounded_of_simple_root (P := sectionFiltration F) p hp he hd

end FormalDerivativeRiemann.GeneralFunctionField
