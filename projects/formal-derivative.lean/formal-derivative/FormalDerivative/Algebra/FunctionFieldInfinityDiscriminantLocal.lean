import FormalDerivative.Algebra.FunctionFieldInfinityIdealQuotientDegree
import FormalDerivative.Algebra.FunctionFieldInfinityRelNormFactorization
import Mathlib.Algebra.Module.Torsion.PrimaryComponent

/-!
# 倒数图判别式与 different 的局部指数

本文件只比较底素理想 `p = (Y)` 上的局部 `p`-primary 部分。
核心不变量是 `Ideal.primaryComponent M p`；它在线性等价下保持，并且对有限直和逐坐标计算。
Smith 标准形给出 `D⁻¹/B` 的局部维数 `v_Y(disc)`，而 CRT 给出 `B/D` 的局部维数
`∑_{Q | p} f_Q v_Q(D)`。
-/

namespace FormalDerivative

noncomputable section

open scoped Polynomial RatFunc nonZeroDivisors DirectSum
open Polynomial FunctionField Module IsDedekindDomain

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

abbrev LocalA := InfinityPolynomialRing F K
abbrev LocalB := InfinityIntegerRing F K

section General

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R)

/-- 线性等价把 `p`-primary 分量映到 `p`-primary 分量。 -/
def primaryComponentCongr {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) :
    Ideal.primaryComponent M p ≃ₗ[R] Ideal.primaryComponent N p :=
  (e.submoduleMap (Ideal.primaryComponent M p)).trans
    (LinearEquiv.ofEq _ _ (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Ideal.primaryComponent_map_mem p (e : M →ₗ[R] N) ⟨x, hx⟩
      · intro hy
        refine ⟨e.symm y,
          Ideal.primaryComponent_map_mem p (e.symm : N →ₗ[R] M) ⟨y, hy⟩, ?_⟩
        exact e.apply_symm_apply y))

theorem finrank_primaryComponent_congr (k : Type*) [Field k] [Algebra k R]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module k M] [Module k N]
    [IsScalarTower k R M] [IsScalarTower k R N]
    (e : M ≃ₗ[R] N) :
    Module.finrank k (Ideal.primaryComponent M p) =
      Module.finrank k (Ideal.primaryComponent N p) := by
  exact (primaryComponentCongr p e).restrictScalars k |>.finrank_eq

/-- 若整个模被 `I^n` 零化，则其 `I`-primary 分量是整个模。 -/
theorem primaryComponent_eq_top_of_isTorsionBySet_pow
    {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R} {n : ℕ}
    (h : ∀ x : M, x ∈ Submodule.torsionBySet R M ↑(I ^ n)) :
    Ideal.primaryComponent M I = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact (Ideal.primaryComponent_mem (I := I) (M := M) x).mpr ⟨n, h x⟩

/-- 若 `K` 是 `S` 的理想且 `p^n` 在 `S` 中的扩张与 `K` 互素，则 `S/K` 没有非零
`p`-primary 元素。 -/
theorem primaryComponent_quotient_eq_bot_of_isCoprime
    {J : Ideal S} (hc : IsCoprime (p.map (algebraMap R S)) J) :
    Ideal.primaryComponent (S ⧸ J) p = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨m, hm⟩ := (Ideal.primaryComponent_mem (I := p) (M := S ⧸ J) x).mp hx
  have hpm : IsCoprime ((p ^ m).map (algebraMap R S)) J := by
    rw [Ideal.map_pow]
    exact hc.pow_left (m := m)
  have hU : ∀ u ∈ (p ^ m).map (algebraMap R S), u • x = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        rw [IsScalarTower.algebraMap_smul S a x]
        exact (Submodule.mem_torsionBySet_iff _ x).mp hm ⟨a, ha⟩
    | zero => simp
    | add y z _ _ hy hz => rw [add_smul, hy, hz, zero_add]
    | smul a y _ hy =>
        change (a * y) • x = 0
        rw [mul_smul, hy, smul_zero]
  obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hpm
  have hV : v • x = 0 := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J (v * y) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right y J hv)
  calc
    x = (1 : S) • x := (one_smul S x).symm
    _ = (u + v) • x := by rw [huv]
    _ = u • x + v • x := add_smul u v x
    _ = 0 := by rw [hU u hu, hV, add_zero]

/-- `p`-primary 分量与有限直积交换。 -/
def primaryComponentPi {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Ideal.primaryComponent (∀ i, M i) p ≃ₗ[R]
      ∀ i, Ideal.primaryComponent (M i) p where
  toFun x i := by
    refine ⟨x.1 i, ?_⟩
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem (I := p) (M := ∀ i, M i) x.1).mp x.2
    exact (Ideal.primaryComponent_mem (I := p) (M := M i) (x.1 i)).mpr
      ⟨n, (Submodule.mem_torsionBySet_iff _ _).mpr fun a => by
        have ha := (Submodule.mem_torsionBySet_iff _ _).mp hn a
        exact congrFun ha i⟩
  invFun x := by
    classical
    choose n hn using fun i =>
      (Ideal.primaryComponent_mem (I := p) (M := M i) (x i).1).mp (x i).2
    let N := Finset.univ.sup n
    refine ⟨fun i => (x i).1, ?_⟩
    apply (Ideal.primaryComponent_mem (I := p) (M := ∀ i, M i) _).mpr
    refine ⟨N, (Submodule.mem_torsionBySet_iff _ _).mpr fun a => ?_⟩
    funext i
    have hni : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have ha : (a : R) ∈ p ^ n i := Ideal.pow_le_pow_right hni a.2
    exact (Submodule.mem_torsionBySet_iff _ _).mp (hn i) ⟨a, ha⟩
  left_inv x := rfl
  right_inv x := by funext i; exact Subtype.ext rfl
  map_add' x y := by funext i; exact Subtype.ext rfl
  map_smul' a x := by funext i; exact Subtype.ext rfl

theorem finrank_primaryComponent_pi (k : Type*) [Field k] [Algebra k R]
    {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module k (M i)] [∀ i, IsScalarTower k R (M i)]
    [∀ i, Module.Finite k (M i)] :
    Module.finrank k (Ideal.primaryComponent (∀ i, M i) p) =
      ∑ i, Module.finrank k (Ideal.primaryComponent (M i) p) := by
  haveI hfin (i : ι) : Module.Finite k (Ideal.primaryComponent (M i) p) := by
    let f : Ideal.primaryComponent (M i) p →ₗ[k] M i :=
      (Submodule.subtype (Ideal.primaryComponent (M i) p)).restrictScalars k
    exact FiniteDimensional.of_injective f (Submodule.subtype_injective _)
  let e : Ideal.primaryComponent (∀ i, M i) p ≃ₗ[k]
      (∀ i, Ideal.primaryComponent (M i) p) :=
    (primaryComponentPi (R := R) (p := p) (M := M)).restrictScalars k
  have he : Module.finrank k (Ideal.primaryComponent (∀ i, M i) p) =
      Module.finrank k (∀ i, Ideal.primaryComponent (M i) p) :=
    LinearEquiv.finrank_eq e
  rw [he]
  exact Module.finrank_pi_fintype (R := k) (M := fun i =>
    Ideal.primaryComponent (M i) p)

end General

section ChartY

variable (b : Module.Basis ι (InfinityPolynomialRing F K) (InfinityIntegerRing F K))

/-- `A/(Y^e)` 的 `F`-维数为 `e`。 -/
theorem finrank_quotient_chartX_pow (e : ℕ) :
    Module.finrank F (InfinityPolynomialRing F K ⧸
      Ideal.span {infinityChartX F K ^ e}) = e := by
  rw [infinity_finrank_quotient_span_singleton F K
    (infinityChartX F K ^ e) (pow_ne_zero e (infinityChartX_ne_zero F K))]
  exact degY_pow F K (infinityChartX F K) e |>.trans (by
    have hY : degY F K (infinityChartX F K) = 1 := by
      unfold degY infinityChartX
      simp
    rw [hY, mul_one])

#print axioms finrank_quotient_chartX_pow

end ChartY

end

end FormalDerivative
