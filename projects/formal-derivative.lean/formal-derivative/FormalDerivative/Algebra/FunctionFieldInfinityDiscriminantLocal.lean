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

open scoped Polynomial RatFunc nonZeroDivisors DirectSum Matrix
  IntermediateField.algebraAdjoinAdjoin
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

universe u

def primaryComponentProd {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] :
    Ideal.primaryComponent (M × N) p ≃ₗ[R]
      Ideal.primaryComponent M p × Ideal.primaryComponent N p where
  toFun x := by
    classical
    choose n hn using (Ideal.primaryComponent_mem (I := p) (M := M × N) x.1).mp x.2
    refine (⟨x.1.1, ?_⟩, ⟨x.1.2, ?_⟩) <;>
      apply (Ideal.primaryComponent_mem (I := p) _ _).mpr <;>
      refine ⟨n, (Submodule.mem_torsionBySet_iff _ _).mpr fun a => ?_⟩
    · exact congrArg Prod.fst ((Submodule.mem_torsionBySet_iff _ _).mp hn a)
    · exact congrArg Prod.snd ((Submodule.mem_torsionBySet_iff _ _).mp hn a)
  invFun x := by
    classical
    choose m hm using (Ideal.primaryComponent_mem (I := p) (M := M) x.1.1).mp x.1.2
    choose n hn using (Ideal.primaryComponent_mem (I := p) (M := N) x.2.1).mp x.2.2
    refine ⟨(x.1.1, x.2.1), ?_⟩
    apply (Ideal.primaryComponent_mem (I := p) (M := M × N) _).mpr
    refine ⟨max m n, (Submodule.mem_torsionBySet_iff _ _).mpr fun a => ?_⟩
    apply Prod.ext
    · have ha : (a : R) ∈ p ^ m := Ideal.pow_le_pow_right (le_max_left m n) a.2
      exact (Submodule.mem_torsionBySet_iff _ _).mp hm ⟨a, ha⟩
    · have ha : (a : R) ∈ p ^ n := Ideal.pow_le_pow_right (le_max_right m n) a.2
      exact (Submodule.mem_torsionBySet_iff _ _).mp hn ⟨a, ha⟩
  left_inv x := rfl
  right_inv x := by exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' x y := by exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_smul' a x := by exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem finrank_primaryComponent_prod (k : Type*) [Field k] [Algebra k R]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module k M] [Module k N] [IsScalarTower k R M] [IsScalarTower k R N]
    [Module.Finite k M] [Module.Finite k N] :
    Module.finrank k (Ideal.primaryComponent (M × N) p) =
      Module.finrank k (Ideal.primaryComponent M p) +
        Module.finrank k (Ideal.primaryComponent N p) := by
  haveI hfinM : Module.Finite k (Ideal.primaryComponent M p) := by
    let f : Ideal.primaryComponent M p →ₗ[k] M :=
      (Submodule.subtype _).restrictScalars k
    exact FiniteDimensional.of_injective f (Submodule.subtype_injective _)
  haveI hfinN : Module.Finite k (Ideal.primaryComponent N p) := by
    let f : Ideal.primaryComponent N p →ₗ[k] N :=
      (Submodule.subtype _).restrictScalars k
    exact FiniteDimensional.of_injective f (Submodule.subtype_injective _)
  let e := (primaryComponentProd (R := R) (p := p) (M := M) (N := N)).restrictScalars k
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod]

/-- 若 `p` 是极大理想，`u ∉ p`，则 `p` 与 `(u)` 互素。 -/
theorem isCoprime_span_singleton_of_notMem_of_isMaximal
    (hp : p.IsMaximal) {u : R} (hu : u ∉ p) :
    IsCoprime p (Ideal.span {u}) := by
  obtain ⟨y, i, hi, hy⟩ := hp.exists_inv hu
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨i, hi, y * u, Ideal.mem_span_singleton.mpr ⟨y, mul_comm y u⟩, ?_⟩
  rw [add_comm]
  exact hy

end General

section ChartY

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (b : Module.Basis ι (InfinityPolynomialRing F K) (InfinityIntegerRing F K))

local instance infinityDiscriminantLocalPolynomialTower :
    IsScalarTower F (InfinityPolynomialRing F K) (InfinityIntegerRing F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance infinityDiscriminantLocalIntegersKTower :
    IsScalarTower F (InfinityIntegerRing F K) K := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [show algebraMap F (InfinityIntegerRing F K) c =
      algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K)
        (algebraMap F (InfinityPolynomialRing F K) c) from rfl,
    ← IsScalarTower.algebraMap_apply (InfinityPolynomialRing F K)
      (InfinityIntegerRing F K) K,
    ← IsScalarTower.algebraMap_apply F (InfinityPolynomialRing F K) K c]

/-- 图表坐标 `Y` 是素元。 -/
theorem infinityChartX_prime : Prime (infinityChartX F K) := by
  let e := infinityPolynomialsAlgEquiv F K
  have hX : infinityChartX F K = e Polynomial.X := rfl
  rw [hX]
  exact (MulEquiv.prime_iff (e : Polynomial F ≃* InfinityPolynomialRing F K)).mpr
    Polynomial.prime_X

/-- `(Y)` 是极大理想。 -/
theorem infinityChartX_ideal_isMaximal' :
    (Ideal.span {infinityChartX F K}).IsMaximal :=
  infinityChartX_ideal_isMaximal F K

/-- `Y ∣ d` 当且仅当 `d ∉ (Y)`。这里记录常用的反向形式。 -/
theorem infinityChartX_notMem_span_singleton_iff_not_dvd
    {d : InfinityPolynomialRing F K} :
    d ∉ Ideal.span {infinityChartX F K} ↔ ¬ infinityChartX F K ∣ d := by
  rw [Ideal.mem_span_singleton]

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

/-- `A/(Y^e)` 的整个商都是 `(Y)`-准素分量。 -/
theorem primaryComponent_quotient_chartX_pow_eq_top (e : ℕ) :
    Ideal.primaryComponent
      (InfinityPolynomialRing F K ⧸ Ideal.span {infinityChartX F K ^ e})
      (Ideal.span {infinityChartX F K}) = ⊤ := by
  apply primaryComponent_eq_top_of_isTorsionBySet_pow (I := Ideal.span {infinityChartX F K})
    (n := e)
  intro x
  apply (Submodule.mem_torsionBySet_iff _ x).mpr
  rintro ⟨a, ha⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (a * r) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Ideal.span_singleton_pow] at ha
  exact Ideal.mul_mem_right r _ ha

theorem finrank_primaryComponent_quotient_chartX_pow (e : ℕ) :
    Module.finrank F (Ideal.primaryComponent
      (InfinityPolynomialRing F K ⧸ Ideal.span {infinityChartX F K ^ e})
      (Ideal.span {infinityChartX F K})) = e := by
  have htop := primaryComponent_quotient_chartX_pow_eq_top F K e
  have eTop : Ideal.primaryComponent
      (InfinityPolynomialRing F K ⧸ Ideal.span {infinityChartX F K ^ e})
      (Ideal.span {infinityChartX F K}) ≃ₗ[F]
      (InfinityPolynomialRing F K ⧸ Ideal.span {infinityChartX F K ^ e}) :=
    (LinearEquiv.ofTop _ htop).restrictScalars F
  rw [LinearEquiv.finrank_eq eTop]
  exact finrank_quotient_chartX_pow F K e

/-- 互素理想的乘积商上，`(Y)`-准素分量的维数等于两个因子商之和。 -/
theorem finrank_primaryComponent_quotient_mul_of_isCoprime
    {I J : Ideal (InfinityPolynomialRing F K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : IsCoprime I J) :
    Module.finrank F (Ideal.primaryComponent
      (InfinityPolynomialRing F K ⧸ (I * J)) (Ideal.span {infinityChartX F K})) =
      Module.finrank F (Ideal.primaryComponent
        (InfinityPolynomialRing F K ⧸ I) (Ideal.span {infinityChartX F K})) +
      Module.finrank F (Ideal.primaryComponent
        (InfinityPolynomialRing F K ⧸ J) (Ideal.span {infinityChartX F K})) := by
  haveI hfinI : Module.Finite F (InfinityPolynomialRing F K ⧸ I) :=
    infinityPolynomialQuotient_finiteDimensional F K hI
  haveI hfinJ : Module.Finite F (InfinityPolynomialRing F K ⧸ J) :=
    infinityPolynomialQuotient_finiteDimensional F K hJ
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  haveI hfinIJ : Module.Finite F (InfinityPolynomialRing F K ⧸ (I * J)) :=
    infinityPolynomialQuotient_finiteDimensional F K hIJ
  let eRing := Ideal.quotientMulEquivQuotientProd I J hcop
  let eAlg : (InfinityPolynomialRing F K ⧸ (I * J)) ≃ₐ[InfinityPolynomialRing F K]
      ((InfinityPolynomialRing F K ⧸ I) × (InfinityPolynomialRing F K ⧸ J)) :=
    AlgEquiv.ofRingEquiv (f := eRing) fun r => by
      change eRing (Ideal.Quotient.mk _ r) = _
      rfl
  let e := eAlg.toLinearEquiv
  have he := finrank_primaryComponent_congr
    (R := InfinityPolynomialRing F K) (p := Ideal.span {infinityChartX F K})
    (k := F) e
  rw [he, finrank_primaryComponent_prod
    (R := InfinityPolynomialRing F K) (p := Ideal.span {infinityChartX F K}) (k := F)]

/-- 单个非零多项式商的 `(Y)`-准素分量维数为 `v_Y(d)`。 -/
theorem finrank_primaryComponent_quotient_span_singleton
    {d : InfinityPolynomialRing F K} (hd0 : d ≠ 0) :
    Module.finrank F (Ideal.primaryComponent
      (InfinityPolynomialRing F K ⧸ Ideal.span {d})
      (Ideal.span {infinityChartX F K})) =
      multiplicity (infinityChartX F K) d := by
  let p : Ideal (InfinityPolynomialRing F K) := Ideal.span {infinityChartX F K}
  have hY0 : infinityChartX F K ≠ 0 := infinityChartX_ne_zero F K
  have hYprime : Prime (infinityChartX F K) := infinityChartX_prime F K
  by_cases hdvd : infinityChartX F K ∣ d
  · have hfin : FiniteMultiplicity (infinityChartX F K) d :=
      FiniteMultiplicity.of_prime_left hYprime hd0
    obtain ⟨u, hd, hu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    let e := multiplicity (infinityChartX F K) d
    let I : Ideal (InfinityPolynomialRing F K) := Ideal.span {infinityChartX F K ^ e}
    let J : Ideal (InfinityPolynomialRing F K) := Ideal.span {u}
    have hu0 : u ≠ 0 := by
      intro hu0
      apply hd0
      rw [hd, hu0, mul_zero]
    have hI0 : I ≠ ⊥ := by
      dsimp only [I]
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact pow_ne_zero e hY0
    have hJ0 : J ≠ ⊥ := by
      dsimp only [J]
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hu0
    have huNotMem : u ∉ p := by
      dsimp only [p]
      rw [Ideal.mem_span_singleton]
      exact hu
    have hcop0 : IsCoprime p J :=
      isCoprime_span_singleton_of_notMem_of_isMaximal p
        (infinityChartX_ideal_isMaximal F K) huNotMem
    have hcop : IsCoprime I J := by
      dsimp only [I]
      rw [← Ideal.span_singleton_pow]
      exact hcop0.pow_left
    have hIJ : I * J = Ideal.span {d} := by
      dsimp only [I, J]
      rw [Ideal.span_singleton_mul_span_singleton, ← hd]
    rw [← hIJ]
    rw [finrank_primaryComponent_quotient_mul_of_isCoprime F K hI0 hJ0 hcop]
    rw [show Module.finrank F (Ideal.primaryComponent
        (InfinityPolynomialRing F K ⧸ I) p) = e by
      exact finrank_primaryComponent_quotient_chartX_pow F K e]
    have hcopMap : IsCoprime (p.map
        (algebraMap (InfinityPolynomialRing F K) (InfinityPolynomialRing F K))) J := by
      simpa using hcop0
    have hbot := primaryComponent_quotient_eq_bot_of_isCoprime
      (R := InfinityPolynomialRing F K) (S := InfinityPolynomialRing F K)
      (p := p) (J := J) hcopMap
    have hbotRank : Module.finrank F (Ideal.primaryComponent
        (InfinityPolynomialRing F K ⧸ J) p) = 0 := by
      rw [hbot]
      exact finrank_bot F (InfinityPolynomialRing F K ⧸ J)
    rw [hbotRank, add_zero]
  · have hcop0 : IsCoprime p (Ideal.span {d}) :=
      isCoprime_span_singleton_of_notMem_of_isMaximal p
        (infinityChartX_ideal_isMaximal F K) (by
          dsimp only [p]
          rw [Ideal.mem_span_singleton]
          exact hdvd)
    have hcopMap : IsCoprime (p.map
        (algebraMap (InfinityPolynomialRing F K) (InfinityPolynomialRing F K)))
        (Ideal.span {d}) := by simpa using hcop0
    have hbot := primaryComponent_quotient_eq_bot_of_isCoprime
      (R := InfinityPolynomialRing F K) (S := InfinityPolynomialRing F K)
      (p := p) (J := Ideal.span {d}) hcopMap
    have hbotRank : Module.finrank F (Ideal.primaryComponent
        (InfinityPolynomialRing F K ⧸ Ideal.span {d}) p) = 0 := by
      rw [hbot]
      exact finrank_bot F (InfinityPolynomialRing F K ⧸ Ideal.span {d})
    rw [hbotRank]
    exact (multiplicity_eq_zero_of_not_dvd hdvd).symm

/-- 理想重数形式：`v_(Y)(d)`。 -/
theorem finrank_primaryComponent_quotient_span_singleton_ideal_multiplicity
    {d : InfinityPolynomialRing F K} (hd0 : d ≠ 0) :
    Module.finrank F (Ideal.primaryComponent
      (InfinityPolynomialRing F K ⧸ Ideal.span {d})
      (Ideal.span {infinityChartX F K})) =
      multiplicity (Ideal.span {infinityChartX F K}) (Ideal.span {d}) := by
  rw [Ideal.multiplicity_span_eq_multiplicity]
  exact finrank_primaryComponent_quotient_span_singleton F K hd0

/-- Smith 系数乘积与原坐标矩阵行列式相伴。 -/
private theorem associated_det_smithNormalFormCoeffs
    {M : Type*} [AddCommGroup M] [Module (InfinityPolynomialRing F K) M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bM : Module.Basis ι (InfinityPolynomialRing F K) M)
    (T : Matrix ι ι (InfinityPolynomialRing F K))
    (c : ι → M) (N : Submodule (InfinityPolynomialRing F K) M)
    (hN : N = Submodule.span (InfinityPolynomialRing F K) (Set.range c))
    (hc : ∀ j, c j = ∑ i, T i j • bM i) (hdet : T.det ≠ 0)
    (hrank : Module.finrank (InfinityPolynomialRing F K) N =
      Module.finrank (InfinityPolynomialRing F K) M) :
    Associated T.det (∏ i, Submodule.smithNormalFormCoeffs bM hrank i) := by
  let A := InfinityPolynomialRing F K
  let f : M →ₗ[A] M := Matrix.toLin bM bM T
  have hf_basis (j : ι) : f (bM j) = ∑ i, T i j • bM i := by
    simp [f, Matrix.toLin_self]
  have hf_range : LinearMap.range f = N := by
    have hf_eq : f = bM.constr A c := by
      apply LinearMap.ext_on bM.span_eq
      intro x hx
      obtain ⟨j, rfl⟩ := Set.mem_range.mp hx
      rw [hf_basis, Module.Basis.constr_basis, hc]
    rw [hf_eq, bM.constr_range, ← hN]
  have hf_inj : Function.Injective f := by
    have hv : Function.Injective (Matrix.mulVec T) :=
      Matrix.mulVec_injective_of_det_ne_zero hdet
    intro x y hxy
    have hrepr : T.mulVec (bM.repr x) = T.mulVec (bM.repr y) := by
      have h := congrArg (fun z => (bM.repr z : ι → A)) hxy
      change (bM.repr (Matrix.toLin bM bM T x) : ι → A) =
        (bM.repr (Matrix.toLin bM bM T y) : ι → A) at h
      rw [Matrix.repr_toLin, Matrix.repr_toLin] at h
      exact h
    have hrep := hv hrepr
    exact bM.ext_elem fun i => congrFun hrep i
  let d : ι → A := Submodule.smithNormalFormCoeffs bM hrank
  let b' : Module.Basis ι A M := Submodule.smithNormalFormTopBasis bM hrank
  let ab' : Module.Basis ι A N := Submodule.smithNormalFormBotBasis bM hrank
  let g : M →ₗ[A] M := Matrix.toLin b' b' (Matrix.diagonal d)
  have hd0 : ∀ i, d i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero bM hrank
  have hdetd : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd0 i
  have hginj : Function.Injective g := by
    have hv : Function.Injective (Matrix.mulVec (Matrix.diagonal d)) :=
      Matrix.mulVec_injective_of_det_ne_zero hdetd
    intro x y hxy
    have hrepr : (Matrix.diagonal d).mulVec (b'.repr x) =
        (Matrix.diagonal d).mulVec (b'.repr y) := by
      have h := congrArg (fun z => (b'.repr z : ι → A)) hxy
      change (b'.repr (Matrix.toLin b' b' (Matrix.diagonal d) x) : ι → A) =
        (b'.repr (Matrix.toLin b' b' (Matrix.diagonal d) y) : ι → A) at h
      rw [Matrix.repr_toLin, Matrix.repr_toLin] at h
      exact h
    exact b'.ext_elem fun i => congrFun (hv hrepr) i
  have hg_basis (i : ι) : g (b' i) = (ab' i : M) := by
    rw [show g (b' i) = ∑ j, (Matrix.diagonal d) j i • b' j from by
      simp [g, Matrix.toLin_self]]
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (Submodule.smithNormalFormBotBasis_def bM hrank i).symm
  have hg_range : LinearMap.range g = N := by
    have hconstr : g = b'.constr A (fun i => (ab' i : M)) := by
      apply LinearMap.ext_on b'.span_eq
      intro x hx
      obtain ⟨i, rfl⟩ := Set.mem_range.mp hx
      rw [Module.Basis.constr_basis, hg_basis]
    rw [hconstr, b'.constr_range]
    have hmap := congrArg (Submodule.map N.subtype) ab'.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at hmap
    have hrange : Set.range (N.subtype ∘ ab') = Set.range (fun i => (ab' i : M)) := rfl
    rw [hrange] at hmap
    exact hmap
  let ef : M ≃ₗ[A] N := (LinearEquiv.ofInjective f hf_inj).trans
    (LinearEquiv.ofEq _ _ hf_range)
  let eg : M ≃ₗ[A] N := (LinearEquiv.ofInjective g hginj).trans
    (LinearEquiv.ofEq _ _ hg_range)
  let e : M ≃ₗ[A] M := eg.trans ef.symm
  have hcomp : ∀ x, g x = f (e x) := by
    intro x
    exact congrArg Subtype.val (ef.apply_symm_apply (eg x)).symm
  have hassoc' := LinearMap.associated_det_of_eq_comp e g f hcomp
  have hdetg : LinearMap.det g = ∏ i, d i := by
    change LinearMap.det (Matrix.toLin b' b' (Matrix.diagonal d)) = ∏ i, d i
    rw [LinearMap.det_toLin, Matrix.det_diagonal]
  have hdetf : LinearMap.det f = T.det := by
    change LinearMap.det (Matrix.toLin bM bM T) = T.det
    rw [LinearMap.det_toLin]
  rw [hdetg, hdetf] at hassoc'
  exact hassoc'.symm

/-- 一般格商的 `(Y)`-准素维数等于坐标矩阵行列式的 `Y`-重数。 -/
theorem finrank_primaryComponent_quotient_eq_multiplicity_det
    {M : Type*} [AddCommGroup M] [Module (InfinityPolynomialRing F K) M]
    [Module F M] [IsScalarTower F (InfinityPolynomialRing F K) M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bM : Module.Basis ι (InfinityPolynomialRing F K) M)
    (T : Matrix ι ι (InfinityPolynomialRing F K))
    (c : ι → M) (N : Submodule (InfinityPolynomialRing F K) M)
    (hN : N = Submodule.span (InfinityPolynomialRing F K) (Set.range c))
    (hc : ∀ j, c j = ∑ i, T i j • bM i) (hdet : T.det ≠ 0) :
    Module.finrank F (Ideal.primaryComponent (M ⧸ N)
      (Ideal.span {infinityChartX F K})) =
      multiplicity (infinityChartX F K) T.det := by
  let A := InfinityPolynomialRing F K
  have hrank : Module.finrank A N = Module.finrank A M := by
    let f : M →ₗ[A] M := Matrix.toLin bM bM T
    have hf_inj : Function.Injective f := by
      have hv : Function.Injective (Matrix.mulVec T) :=
        Matrix.mulVec_injective_of_det_ne_zero hdet
      intro x y hxy
      have hrepr : T.mulVec (bM.repr x) = T.mulVec (bM.repr y) := by
        have h := congrArg (fun z => (bM.repr z : ι → A)) hxy
        change (bM.repr (Matrix.toLin bM bM T x) : ι → A) =
          (bM.repr (Matrix.toLin bM bM T y) : ι → A) at h
        rw [Matrix.repr_toLin, Matrix.repr_toLin] at h
        exact h
      exact bM.ext_elem fun i => congrFun (hv hrepr) i
    have hf_range : LinearMap.range f = N := by
      have hf_basis (j : ι) : f (bM j) = ∑ i, T i j • bM i := by
        simp [f, Matrix.toLin_self]
      have hf_eq : f = bM.constr A c := by
        apply LinearMap.ext_on bM.span_eq
        intro x hx
        obtain ⟨j, rfl⟩ := Set.mem_range.mp hx
        rw [hf_basis, Module.Basis.constr_basis, hc]
      rw [hf_eq, bM.constr_range, ← hN]
    rw [← hf_range, LinearMap.finrank_range_of_inj hf_inj,
      Module.finrank_eq_card_basis bM]
  classical
  let d : ι → A := Submodule.smithNormalFormCoeffs bM hrank
  have hd0 : ∀ i, d i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero bM hrank
  have hfin (i : ι) : Module.Finite F (A ⧸ Ideal.span {d i}) := by
    apply infinityPolynomialQuotient_finiteDimensional F K
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hd0 i
  haveI hfinI (i : ι) := hfin i
  let e : (M ⧸ N) ≃ₗ[A] ∀ i, A ⧸ Ideal.span {d i} :=
    N.quotientEquivPiSpan bM hrank
  have he := finrank_primaryComponent_congr (R := A)
    (p := Ideal.span {infinityChartX F K}) (k := F) e
  rw [he]
  have hsum := finrank_primaryComponent_pi (R := A)
    (p := Ideal.span {infinityChartX F K}) (k := F)
    (M := fun i => A ⧸ Ideal.span {d i})
  rw [hsum]
  have hdiag : ∀ i, Module.finrank F (Ideal.primaryComponent
      (A ⧸ Ideal.span {d i}) (Ideal.span {infinityChartX F K})) =
      multiplicity (infinityChartX F K) (d i) := fun i =>
    finrank_primaryComponent_quotient_span_singleton F K (hd0 i)
  rw [Finset.sum_congr rfl fun i _ => hdiag i]
  have hassoc := associated_det_smithNormalFormCoeffs F K bM T c N hN hc hdet hrank
  have hdetMult : multiplicity (infinityChartX F K) T.det =
      multiplicity (infinityChartX F K) (∏ i, d i) :=
    multiplicity_eq_of_associated_right hassoc
  rw [hdetMult]
  have hprod : multiplicity (infinityChartX F K) (∏ i, d i) =
      ∑ i, multiplicity (infinityChartX F K) (d i) := by
    classical
    have hem := Finset.emultiplicity_prod (p := infinityChartX F K)
      (infinityChartX_prime F K) Finset.univ d
    have hfinProd : FiniteMultiplicity (infinityChartX F K) (∏ i, d i) :=
      FiniteMultiplicity.of_prime_left (infinityChartX_prime F K)
        (Finset.prod_ne_zero_iff.mpr fun i _ => hd0 i)
    rw [hfinProd.emultiplicity_eq_multiplicity] at hem
    have hfinI (i : ι) : FiniteMultiplicity (infinityChartX F K) (d i) :=
      FiniteMultiplicity.of_prime_left (infinityChartX_prime F K) (hd0 i)
    simp_rw [(hfinI _).emultiplicity_eq_multiplicity] at hem
    exact_mod_cast hem
  rw [hprod]

private theorem infinityTraceDualBasis_repr_b_val_local (j i : ι) :
    (infinityTraceDualBasis F K ι b).repr
        (infinityBInTraceDual F K (b j)) i =
      infinityTraceCoeff F K ι b j i := by
  let z := infinityBInTraceDual F K (b j)
  let c : ι → InfinityPolynomialRing F K := (infinityTraceDualBasis F K ι b).repr z
  let db := (infinityIdealFieldBasis F K ι b).traceDual
  have hzsum : z = ∑ k, c k • infinityTraceDualBasis F K ι b k :=
    (infinityTraceDualBasis F K ι b).sum_repr z |>.symm
  have hzK : (b j : K) = ∑ k,
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K) (c k) • db k := by
    have h := congrArg Subtype.val hzsum
    calc
      (b j : K) = Subtype.val z := rfl
      _ = Subtype.val (∑ k, c k • infinityTraceDualBasis F K ι b k) := h
      _ = ∑ k, Subtype.val (c k • infinityTraceDualBasis F K ι b k) := by
        exact map_sum (infinityTraceDualA F K).subtype _ Finset.univ
      _ = ∑ k, c k • (infinityTraceDualBasis F K ι b k : K) := by
        exact Finset.sum_congr rfl (fun k _ =>
          Submodule.coe_smul_of_tower (S := InfinityPolynomialRing F K)
            (c k) (infinityTraceDualBasis F K ι b k))
      _ = ∑ k, algebraMap (InfinityPolynomialRing F K)
          ↥(infinityChartField F K) (c k) • db k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [IsScalarTower.algebraMap_smul ↥(infinityChartField F K)]
        congr 1
        rw [infinityTraceDualBasis]
        rw [Basis.mk_apply]
        rfl
  have hcoord : db.repr (b j : K) = fun k =>
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K) (c k) := by
    rw [hzK]
    exact Basis.repr_sum_self db (fun k =>
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K) (c k))
  have hK : db.repr (b j : K) i =
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K)
        (infinityTraceCoeff F K ι b j i) := by
    rw [Module.Basis.traceDual_repr_apply]
    rw [show (infinityIdealFieldBasis F K ι b) i = (b i : K) from
      infinityIdealFieldBasis_apply F K ι b i]
    change Algebra.traceForm ↥(infinityChartField F K) K (b j : K) (b i : K) = _
    rw [Algebra.traceForm_apply]
    exact (infinityTraceCoeff_spec F K ι b j i).symm
  have hmap : algebraMap (InfinityPolynomialRing F K)
      ↥(infinityChartField F K) (c i) =
      algebraMap (InfinityPolynomialRing F K) ↥(infinityChartField F K)
        (infinityTraceCoeff F K ι b j i) := by
    rw [← congrFun hcoord i, hK]
  exact IsFractionRing.injective (InfinityPolynomialRing F K)
    ↥(infinityChartField F K) hmap

private theorem infinityIntegralInTraceDual_eq_span_local :
    infinityIntegralInTraceDual F K =
      Submodule.span (InfinityPolynomialRing F K)
        (Set.range (fun j => infinityBInTraceDual F K (b j))) := by
  let c : ι → infinityTraceDualA F K := fun j => infinityBInTraceDual F K (b j)
  let φ : InfinityIntegerRing F K →ₗ[InfinityPolynomialRing F K]
      infinityTraceDualA F K :=
    { toFun := infinityBInTraceDual F K
      map_add' := fun (x y : InfinityIntegerRing F K) => by
        apply Subtype.ext
        change ((x + y : InfinityIntegerRing F K) : K) = (x : K) + (y : K)
        exact map_add (algebraMap (InfinityIntegerRing F K) K) x y
      map_smul' := fun a x => by
        apply Subtype.ext
        exact (Submodule.coe_smul_of_tower (S := InfinityPolynomialRing F K)
          a (infinityBInTraceDual F K x)).symm }
  have hφ : φ = b.constr (InfinityPolynomialRing F K) c := by
    apply b.ext
    intro j
    exact (Module.Basis.constr_basis (S := InfinityPolynomialRing F K) b c j).symm
  have hrange : LinearMap.range φ = infinityIntegralInTraceDual F K := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      change infinityBInTraceDual F K y ∈ infinityIntegralInTraceDual F K
      rw [infinityIntegralInTraceDual, Submodule.mem_comap]
      exact Submodule.mem_one.mpr ⟨y, rfl⟩
    · intro hz
      rw [infinityIntegralInTraceDual, Submodule.mem_comap] at hz
      obtain ⟨y, hy⟩ := Submodule.mem_one.mp hz
      refine ⟨y, Subtype.ext ?_⟩
      change (y : K) = (z : K)
      exact hy
  rw [← hrange, hφ, b.constr_range]

/-- **A 的局部判别式等式**：迹对偶格商的 `(Y)`-准素分量维数等于
`v_Y(infinityDiscA)`。 -/
theorem finrank_primaryComponent_traceDual_quotient_eq_multiplicity_discA :
    Module.finrank F (Ideal.primaryComponent
      (infinityTraceDualA F K ⧸ infinityIntegralInTraceDual F K)
      (Ideal.span {infinityChartX F K})) =
      multiplicity (infinityChartX F K) (infinityDiscA F K ι b) := by
  classical
  have hc : ∀ j, infinityBInTraceDual F K (b j) =
      ∑ i, infinityTraceCoeff F K ι b j i • infinityTraceDualBasis F K ι b i := by
    intro j
    exact (infinityTraceDualBasis F K ι b).sum_repr
      (infinityBInTraceDual F K (b j)) |>.symm.trans
      (Finset.sum_congr rfl (fun i _ => by
        rw [infinityTraceDualBasis_repr_b_val_local F K b j i]))
  have hdet : (infinityTraceMatrixPoly F K ι b).det ≠ 0 :=
    infinityDiscA_ne_zero F K ι b
  have hmain := finrank_primaryComponent_quotient_eq_multiplicity_det F K
    (bM := infinityTraceDualBasis F K ι b)
    (c := fun j => infinityBInTraceDual F K (b j))
    (T := (infinityTraceMatrixPoly F K ι b)ᵀ)
    (N := infinityIntegralInTraceDual F K)
    (hN := infinityIntegralInTraceDual_eq_span_local F K b)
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
  rw [hmain, Matrix.det_transpose]
  rfl

/-- 理想重数形式的 A。 -/
theorem finrank_primaryComponent_traceDual_quotient_eq_multiplicity_span_discA :
    Module.finrank F (Ideal.primaryComponent
      (infinityTraceDualA F K ⧸ infinityIntegralInTraceDual F K)
      (Ideal.span {infinityChartX F K})) =
      multiplicity (Ideal.span {infinityChartX F K})
        (Ideal.span {infinityDiscA F K ι b}) := by
  rw [Ideal.multiplicity_span_eq_multiplicity]
  exact finrank_primaryComponent_traceDual_quotient_eq_multiplicity_discA F K b

/-- 从 `𝔇∞⁻¹/B` 到迹对偶格商的线性等价保持 `(Y)`-准素分量。 -/
private theorem finrank_primaryComponent_differentInverse_quotient_aux :
    Module.finrank F (Ideal.primaryComponent
      (infinityDifferentInverseA F K ⧸ infinityIntegralInDifferentInverse F K)
      (Ideal.span {infinityChartX F K})) =
      Module.finrank F (Ideal.primaryComponent
        (infinityTraceDualA F K ⧸ infinityIntegralInTraceDual F K)
        (Ideal.span {infinityChartX F K})) := by
  have hDA := infinityDifferentInverseA_eq_traceDualA F K
  let e0 : infinityDifferentInverseA F K ≃ₗ[InfinityPolynomialRing F K]
      infinityTraceDualA F K := LinearEquiv.ofEq _ _ hDA
  have hmap : Submodule.map (e0 : infinityDifferentInverseA F K →ₗ[InfinityPolynomialRing F K]
      infinityTraceDualA F K) (infinityIntegralInDifferentInverse F K) =
      infinityIntegralInTraceDual F K := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ((e0 x : infinityTraceDualA F K) : K) ∈
        (1 : Submodule (InfinityIntegerRing F K) K).restrictScalars
          (InfinityPolynomialRing F K)
      exact hx
    · intro hy
      refine ⟨e0.symm y, ?_, e0.apply_symm_apply y⟩
      change ((e0.symm y : infinityDifferentInverseA F K) : K) ∈
        (1 : Submodule (InfinityIntegerRing F K) K).restrictScalars
          (InfinityPolynomialRing F K)
      exact hy
  let qe := Submodule.Quotient.equiv (infinityIntegralInDifferentInverse F K)
    (infinityIntegralInTraceDual F K) e0 hmap
  exact finrank_primaryComponent_congr
    (R := InfinityPolynomialRing F K) (p := Ideal.span {infinityChartX F K})
    (k := F) qe

/-- **A 的另一形式**：`𝔇∞⁻¹/B` 的局部准素维数等于 `v_Y(discA)`。 -/
theorem finrank_primaryComponent_differentInverse_quotient_eq_multiplicity_discA :
    Module.finrank F (Ideal.primaryComponent
      (infinityDifferentInverseA F K ⧸ infinityIntegralInDifferentInverse F K)
      (Ideal.span {infinityChartX F K})) =
      multiplicity (infinityChartX F K) (infinityDiscA F K ι b) := by
  rw [finrank_primaryComponent_differentInverse_quotient_aux F K,
    finrank_primaryComponent_traceDual_quotient_eq_multiplicity_discA F K b]

#print axioms finrank_primaryComponent_traceDual_quotient_eq_multiplicity_discA
#print axioms finrank_primaryComponent_traceDual_quotient_eq_multiplicity_span_discA
#print axioms finrank_primaryComponent_differentInverse_quotient_eq_multiplicity_discA

end ChartY

section DifferentQuotient

local instance infinityDiscriminantLocalDifferentPolynomialTower :
    IsScalarTower F (InfinityPolynomialRing F K) (InfinityIntegerRing F K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- 若 `Q` 不位于 `(Y)` 上方，则 `(Y)` 与 `Q^e` 互素。 -/
theorem isCoprime_chartX_primePow_of_not_primesOver
    {Q : Ideal (InfinityIntegerRing F K)} [Q.IsPrime] (hQ0 : Q ≠ ⊥)
    (hQover : Q ∉ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegerRing F K))
    (e : ℕ) :
    IsCoprime ((Ideal.span {infinityChartX F K}).map
      (algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K))) (Q ^ e) := by
  have hpMax : (Ideal.span {infinityChartX F K}).IsMaximal :=
    infinityChartX_ideal_isMaximal F K
  have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal ‹Q.IsPrime› hQ0
  have hcop : IsCoprime
      ((Ideal.span {infinityChartX F K}).map
        (algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K))) Q := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hsup
    obtain ⟨M, hMmax, hMle⟩ := Ideal.exists_le_maximal
      ((Ideal.span {infinityChartX F K}).map
        (algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) ⊔ Q) hsup
    have hMQ : M = Q := (hQmax.eq_of_le hMmax.ne_top
      (le_trans le_sup_right hMle)).symm
    subst M
    have hQle : (Ideal.span {infinityChartX F K}).map
        (algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) ≤ Q :=
      le_trans le_sup_left hMle
    have hle : Ideal.span {infinityChartX F K} ≤ Q.under (InfinityPolynomialRing F K) := by
      rw [Ideal.map_le_iff_le_comap] at hQle
      exact hQle
    have heq : Q.under (InfinityPolynomialRing F K) =
        Ideal.span {infinityChartX F K} :=
      hpMax.eq_of_le (Ideal.comap_ne_top _ ‹Q.IsPrime›.ne_top) hle |>.symm
    apply hQover
    exact ⟨‹Q.IsPrime›, (Ideal.liesOver_iff _ _).mpr heq.symm⟩
  exact hcop.pow_right (n := e)

/-- 单个 `Q^e` 商的 `(Y)`-准素维数：`Q` 在 `(Y)` 上方时为
`e * finrank F (B/Q)`，否则为零。 -/
theorem finrank_primaryComponent_quotient_primePow
    {Q : Ideal (InfinityIntegerRing F K)} (hQ : Prime Q) (e : ℕ) :
    Module.finrank F (Ideal.primaryComponent (InfinityIntegerRing F K ⧸ Q ^ e)
      (Ideal.span {infinityChartX F K})) =
      @ite ℕ (Q.LiesOver (Ideal.span {infinityChartX F K})) (Classical.propDecidable _)
        (e * Module.finrank F (InfinityIntegerRing F K ⧸ Q)) 0 := by
  classical
  haveI : (Ideal.span {infinityChartX F K}).IsMaximal :=
    infinityChartX_ideal_isMaximal F K
  have hQ0 : Q ≠ ⊥ := hQ.ne_zero
  have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQ
  by_cases hover : Q.LiesOver (Ideal.span {infinityChartX F K})
  · have hlies : Q.LiesOver (Ideal.span {infinityChartX F K}) := hover
    have hmap : (Ideal.span {infinityChartX F K}).map
        (algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) ≤ Q := by
      rw [Ideal.liesOver_iff_dvd_map hQprime.ne_top] at hlies
      exact Ideal.le_of_dvd hlies
    have hpow : (Ideal.span {infinityChartX F K}).map
        (algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) ^ e ≤ Q ^ e := by
      induction e with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, pow_succ]
          exact mul_le_mul' ih hmap
    have htop : Ideal.primaryComponent (InfinityIntegerRing F K ⧸ Q ^ e)
        (Ideal.span {infinityChartX F K}) = ⊤ := by
      apply primaryComponent_eq_top_of_isTorsionBySet_pow
        (I := Ideal.span {infinityChartX F K}) (n := e)
      intro x
      apply (Submodule.mem_torsionBySet_iff _ x).mpr
      rintro ⟨a, ha⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change a • Ideal.Quotient.mk _ r = 0
      rw [← IsScalarTower.algebraMap_smul (InfinityIntegerRing F K) a
        (Ideal.Quotient.mk (Q ^ e) r)]
      change (algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K) a) •
        (Ideal.Quotient.mk (Q ^ e) r) = 0
      change Ideal.Quotient.mk (Q ^ e)
        (algebraMap (InfinityPolynomialRing F K) (InfinityIntegerRing F K) a * r) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mul_mem_right r _ (hpow ?_)
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ha
    have eTop : Ideal.primaryComponent (InfinityIntegerRing F K ⧸ Q ^ e)
        (Ideal.span {infinityChartX F K}) ≃ₗ[F]
        (InfinityIntegerRing F K ⧸ Q ^ e) :=
      (LinearEquiv.ofTop _ htop).restrictScalars F
    rw [LinearEquiv.finrank_eq eTop, infinity_finrank_quotient_primePow F K Q hQ0 e]
    simp [hover]
  · have hover' : Q ∉ (Ideal.span {infinityChartX F K}).primesOver
        (InfinityIntegerRing F K) := by
      intro h
      exact hover h.2
    have hcop := isCoprime_chartX_primePow_of_not_primesOver F K hQ0 hover' e
    have hbot := primaryComponent_quotient_eq_bot_of_isCoprime
      (R := InfinityPolynomialRing F K) (S := InfinityIntegerRing F K)
      (p := Ideal.span {infinityChartX F K}) (J := Q ^ e) hcop
    have hrank : Module.finrank F (Ideal.primaryComponent
        (InfinityIntegerRing F K ⧸ Q ^ e) (Ideal.span {infinityChartX F K})) = 0 := by
      rw [hbot]
      exact finrank_bot F (InfinityIntegerRing F K ⧸ Q ^ e)
    rw [hrank]
    simp [hover]

/-- `B` 的互素理想乘积商上，局部准素维数相加。 -/
theorem finrank_primaryComponent_quotient_mul_of_isCoprime_B
    {I J : Ideal (InfinityIntegerRing F K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : IsCoprime I J) :
    Module.finrank F (Ideal.primaryComponent
      (InfinityIntegerRing F K ⧸ (I * J)) (Ideal.span {infinityChartX F K})) =
      Module.finrank F (Ideal.primaryComponent
        (InfinityIntegerRing F K ⧸ I) (Ideal.span {infinityChartX F K})) +
      Module.finrank F (Ideal.primaryComponent
        (InfinityIntegerRing F K ⧸ J) (Ideal.span {infinityChartX F K})) := by
  haveI hfinI : Module.Finite F (InfinityIntegerRing F K ⧸ I) :=
    infinityIdealQuotient_finiteDimensional F K I hI
  haveI hfinJ : Module.Finite F (InfinityIntegerRing F K ⧸ J) :=
    infinityIdealQuotient_finiteDimensional F K J hJ
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  haveI hfinIJ : Module.Finite F (InfinityIntegerRing F K ⧸ (I * J)) :=
    infinityIdealQuotient_finiteDimensional F K (I * J) hIJ
  let eRing := Ideal.quotientMulEquivQuotientProd I J hcop
  let eAlg : (InfinityIntegerRing F K ⧸ (I * J)) ≃ₐ[InfinityIntegerRing F K]
      ((InfinityIntegerRing F K ⧸ I) × (InfinityIntegerRing F K ⧸ J)) :=
    AlgEquiv.ofRingEquiv (f := eRing) fun r => by
      change eRing (Ideal.Quotient.mk _ r) = _
      rfl
  let eB := eAlg.toLinearEquiv
  let e : (InfinityIntegerRing F K ⧸ (I * J)) ≃ₗ[InfinityPolynomialRing F K]
      ((InfinityIntegerRing F K ⧸ I) × (InfinityIntegerRing F K ⧸ J)) :=
    eB.restrictScalars (InfinityPolynomialRing F K)
  have he := finrank_primaryComponent_congr
    (R := InfinityPolynomialRing F K) (p := Ideal.span {infinityChartX F K})
    (k := F) e
  rw [he, finrank_primaryComponent_prod
    (R := InfinityPolynomialRing F K) (p := Ideal.span {infinityChartX F K}) (k := F)]

/-- 任意非零理想的 `(Y)`-准素维数等于其在 `(Y)` 上方各位置的局部除子次数。 -/
theorem int_finrank_primaryComponent_quotient_eq_degree_zeroPart
    (I : Ideal (InfinityIntegerRing F K)) (hI : I ≠ ⊥) :
    (Module.finrank F (Ideal.primaryComponent
      (InfinityIntegerRing F K ⧸ I) (Ideal.span {infinityChartX F K})) : ℤ) =
      infinityDivisorDegree F K
        ((infinityIdealMultiplicityFinsupp F K I).filter (infinityOverZero F K)) := by
  classical
  let pY : Ideal (InfinityPolynomialRing F K) := Ideal.span {infinityChartX F K}
  haveI : pY.IsMaximal := infinityChartX_ideal_isMaximal F K
  let Q : Ideal (InfinityIntegerRing F K) → Prop := fun J => J ≠ ⊥ →
    (Module.finrank F (Ideal.primaryComponent
      (InfinityIntegerRing F K ⧸ J) pY) : ℤ) =
      infinityDivisorDegree F K
        ((infinityIdealMultiplicityFinsupp F K J).filter (infinityOverZero F K))
  have h0 : Q ⊥ := fun h => absurd rfl h
  have h1 : ∀ {I : Ideal (InfinityIntegerRing F K)}, IsUnit I → Q I := by
    intro I hI hI_ne
    have hItop : I = ⊤ := Ideal.isUnit_iff.mp hI
    subst I
    have hsub : Subsingleton (InfinityIntegerRing F K ⧸
        (⊤ : Ideal (InfinityIntegerRing F K))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    have hzero : Module.finrank F (InfinityIntegerRing F K ⧸
        (⊤ : Ideal (InfinityIntegerRing F K))) = 0 :=
      @Module.finrank_zero_of_subsingleton F
        (InfinityIntegerRing F K ⧸ (⊤ : Ideal (InfinityIntegerRing F K))) _ _ _ _ hsub
    have hpzero : Module.finrank F (Ideal.primaryComponent
        (InfinityIntegerRing F K ⧸ (⊤ : Ideal (InfinityIntegerRing F K))) pY) = 0 := by
      haveI : Subsingleton (Ideal.primaryComponent
          (InfinityIntegerRing F K ⧸ (⊤ : Ideal (InfinityIntegerRing F K))) pY) := inferInstance
      exact @Module.finrank_zero_of_subsingleton F
        (Ideal.primaryComponent
          (InfinityIntegerRing F K ⧸ (⊤ : Ideal (InfinityIntegerRing F K))) pY)
        _ _ _ _ (inferInstance : Subsingleton
          (Ideal.primaryComponent
            (InfinityIntegerRing F K ⧸ (⊤ : Ideal (InfinityIntegerRing F K))) pY))
    rw [hpzero]
    rw [show infinityIdealMultiplicityFinsupp F K (⊤ : Ideal _) = 0 from
      infinityIdealMultiplicityFinsupp_top F K]
    simp [infinityDivisorDegree, Finsupp.sum]
  have hpr : ∀ {P : Ideal (InfinityIntegerRing F K)} (e : ℕ), Prime P → Q (P ^ e) := by
    intro P e hP hPne
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
    let P0 : InfinityPlace F K := ⟨P, hPprime, hP0⟩
    have hsupp : ∀ R : InfinityPlace F K, R ≠ P0 → multiplicity R.asIdeal (P ^ e) = 0 := by
      intro R hR
      apply multiplicity_eq_zero_of_not_dvd
      intro hdvd
      have hRprime := Ideal.prime_of_isPrime R.ne_bot R.isPrime
      have hRP : R.asIdeal ∣ P := hRprime.dvd_of_dvd_pow hdvd
      have hle : P ≤ R.asIdeal := Ideal.le_of_dvd hRP
      have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal hPprime hP0
      have hPR : P = R.asIdeal := hPmax.eq_of_le R.isPrime.ne_top hle
      exact hR (IsDedekindDomain.HeightOneSpectrum.ext hPR.symm)
    have hmultP : multiplicity P (P ^ e) = e := by
      rw [multiplicity_pow hP]
      have hfin : FiniteMultiplicity P P := FiniteMultiplicity.of_prime_left hP hP0
      rw [multiplicity_self hfin, mul_one]
    have hfin_eq : infinityIdealMultiplicityFinsupp F K (P ^ e) =
        Finsupp.single P0 (e : ℤ) := by
      ext R
      rw [infinityIdealMultiplicityFinsupp_apply]
      by_cases hR : R = P0
      · subst R
        rw [Finsupp.single_eq_same, hmultP]
      · rw [Finsupp.single_eq_of_ne hR, hsupp R hR, Nat.cast_zero]
    rw [finrank_primaryComponent_quotient_primePow F K hP e]
    rw [hfin_eq]
    by_cases hover : P.LiesOver pY
    · have hover0 : infinityOverZero F K P0 := ⟨hPprime, hover⟩
      have hif : (Finsupp.single P0 (e : ℤ)).filter (infinityOverZero F K) =
          Finsupp.single P0 (e : ℤ) := by
        ext R
        by_cases hR : R = P0
        · subst R; simp [hover0]
        · simp [Finsupp.filter_apply, Finsupp.single_eq_of_ne hR]
      rw [hif, ite_eq_left hover]
      push_cast
      rw [infinityDivisorDegree, Finsupp.sum_single_index (by simp)]
      simp [P0, infinityDegree]
    · have hover0 : ¬ infinityOverZero F K P0 := fun h => hover h.2
      have hif : (Finsupp.single P0 (e : ℤ)).filter (infinityOverZero F K) = 0 := by
        ext R
        by_cases hR : R = P0
        · subst R; simp [hover0]
        · simp [Finsupp.filter_apply, Finsupp.single_eq_of_ne hR]
      rw [hif, ite_eq_right hover]
      simp [infinityDivisorDegree]
  have hcp : ∀ {I J : Ideal (InfinityIntegerRing F K)},
      IsRelPrime I J → Q I → Q J → Q (I * J) := by
    intro I J hrel hI hJ hIJ
    have hI0 : I ≠ ⊥ := by rintro rfl; exact hIJ (by simp)
    have hJ0 : J ≠ ⊥ := by rintro rfl; exact hIJ (by simp)
    have hcop : IsCoprime I J := ideal_isCoprime_of_isRelPrime hrel
    have hdim := finrank_primaryComponent_quotient_mul_of_isCoprime_B F K hI0 hJ0 hcop
    have hsum : infinityDivisorDegree F K
        ((infinityIdealMultiplicityFinsupp F K (I * J)).filter (infinityOverZero F K)) =
        infinityDivisorDegree F K
          ((infinityIdealMultiplicityFinsupp F K I).filter (infinityOverZero F K)) +
        infinityDivisorDegree F K
          ((infinityIdealMultiplicityFinsupp F K J).filter (infinityOverZero F K)) := by
      rw [infinityIdealMultiplicityFinsupp_mul F K I J hI0 hJ0, Finsupp.filter_add]
      exact infinityDivisorDegree_add F K _ _
    rw [hdim, Nat.cast_add, hI hI0, hJ hJ0, hsum]
  exact UniqueFactorizationMonoid.induction_on_coprime I h0 h1 hpr hcp hI

/-- `B/𝔇∞` 与 `𝔇∞⁻¹/B` 的局部 `(Y)`-准素维数相同。 -/
theorem finrank_primaryComponent_differentIdeal_eq_differentInverse :
    Module.finrank F (Ideal.primaryComponent
      (InfinityIntegerRing F K ⧸
        differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K))
      (Ideal.span {infinityChartX F K})) =
    Module.finrank F (Ideal.primaryComponent
      (infinityDifferentInverseA F K ⧸ infinityIntegralInDifferentInverse F K)
      (Ideal.span {infinityChartX F K})) := by
  let A := InfinityPolynomialRing F K
  let B := InfinityIntegerRing F K
  let D : Ideal B := differentIdeal A B
  let Df : FractionalIdeal B⁰ K := D
  let Di : FractionalIdeal B⁰ K := Df⁻¹
  have hD0 : Df ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_ne_zero' (by simp)]
    exact infinityDifferentIdeal_ne_bot' F K
  have h1inv : (1 : FractionalIdeal B⁰ K) ≤ Di := by
    have h := (FractionalIdeal.le_inv_comm (A := B) (K := K)
      (I := Df) (J := 1) hD0
      (one_ne_zero : (1 : FractionalIdeal B⁰ K) ≠ 0)).mp
      (by simpa using (FractionalIdeal.coeIdeal_le_one (I := D) : Df ≤ 1))
    simpa [Di] using h
  have hH : (1 : FractionalIdeal B⁰ K) * 1 = Di * Df := by
    rw [one_mul, mul_comm, mul_inv_cancel₀ hD0]
  let e := FractionalIdeal.quotientEquiv (R := B) (K := K)
    1 Df Di 1 hH FractionalIdeal.coeIdeal_le_one h1inv one_ne_zero one_ne_zero
  let M1 : Submodule B K := (1 : FractionalIdeal B⁰ K)
  let qD : Submodule B M1 := (Df : Submodule B K).comap M1.subtype
  let p : Submodule B K := (Di : Submodule B K)
  let q1 : Submodule B p :=
    ((1 : FractionalIdeal B⁰ K) : Submodule B K).comap p.subtype
  let f : B →ₗ[B] K := Algebra.linearMap B K
  have hf : Function.Injective f := FaithfulSMul.algebraMap_injective B K
  let e0 : B ≃ₗ[B] f.range := LinearEquiv.ofInjective f hf
  have hrange : f.range = M1 :=
    Submodule.one_eq_range.symm.trans FractionalIdeal.coeToSubmodule_one.symm
  let eB : B ≃ₗ[B] M1 := e0.trans (LinearEquiv.ofEq f.range M1 hrange)
  have hmapD : Submodule.map (eB : B →ₗ[B] M1) D = qD := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change algebraMap B K x ∈ (Df : Submodule B K)
      exact (FractionalIdeal.mem_coeIdeal B⁰).mpr ⟨x, hx, rfl⟩
    · intro hy
      have hy' : (y : K) ∈ (Df : Submodule B K) := hy
      obtain ⟨x, hx, hxy⟩ := (FractionalIdeal.mem_coeIdeal B⁰).mp hy'
      refine ⟨x, hx, ?_⟩
      apply Subtype.ext
      change algebraMap B K x = (y : K)
      exact hxy
  let eLeftQ := Submodule.Quotient.equiv D qD eB hmapD
  let q1r : Submodule A p := q1.restrictScalars A
  let eRestr : (p ⧸ q1r) ≃ₗ[A] (p ⧸ q1) :=
    Submodule.Quotient.restrictScalarsEquiv A q1
  let pA : Submodule A K := p.restrictScalars A
  let qA : Submodule A pA :=
    (((1 : FractionalIdeal B⁰ K) : Submodule B K).restrictScalars A).comap pA.subtype
  let eDA : pA ≃ₗ[B] p := Submodule.restrictScalarsEquiv A B K p
  have hmapA : Submodule.map (eDA.restrictScalars A : pA →ₗ[A] p) qA = q1r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨eDA.symm y, hy, ?_⟩
      exact eDA.apply_symm_apply y
  let eRightQ := Submodule.Quotient.equiv qA q1r (eDA.restrictScalars A) hmapA
  let eTotal : (B ⧸ D) ≃ₗ[A] (pA ⧸ qA) :=
    (eLeftQ.restrictScalars A).trans (e.restrictScalars A) |>.trans
      eRestr.symm |>.trans eRightQ.symm
  have hcongr := finrank_primaryComponent_congr (R := A)
    (p := Ideal.span {infinityChartX F K}) (k := F)
    (M := B ⧸ D) (N := pA ⧸ qA) eTotal
  have hone : ((1 : FractionalIdeal B⁰ K) : Submodule B K) = 1 :=
    FractionalIdeal.coeToSubmodule_one
  have hqA : qA = infinityIntegralInDifferentInverse F K := by
    simp only [qA, hone, infinityIntegralInDifferentInverse]
    rfl
  rw [hqA] at hcongr
  exact hcongr

/-- **B 阶段**：`B/𝔇∞` 的 `(Y)`-准素维数（整数形式）等于 `δ∞⁰`。 -/
theorem int_finrank_primaryComponent_differentIdeal_eq_degree_zeroPart :
    (Module.finrank F (Ideal.primaryComponent
      (InfinityIntegerRing F K ⧸
        differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K))
      (Ideal.span {infinityChartX F K})) : ℤ) =
      infinityDivisorDegree F K (infinityDifferentZeroPart F K) := by
  have hDne : differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K) ≠ ⊥ :=
    infinityDifferentIdeal_ne_bot' F K
  have hmain := int_finrank_primaryComponent_quotient_eq_degree_zeroPart F K
    (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) hDne
  have hfin_eq : infinityIdealMultiplicityFinsupp F K
      (differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) =
      infinityDifferentExponentFinsupp F K := by
    ext Q
    simp [infinityIdealMultiplicityFinsupp_apply,
      infinityDifferentExponentFinsupp_apply, infinityDifferentExponent]
  rw [hmain, hfin_eq]
  rfl

#print axioms int_finrank_primaryComponent_quotient_eq_degree_zeroPart
#print axioms int_finrank_primaryComponent_differentIdeal_eq_degree_zeroPart

/-- **最终局部等式（整数形式）**：`v_Y(discA) = δ∞⁰`。
证明只使用 Smith 标准形、局部素理想幂分解和余不同的局部等价，
不使用任何全局次数等式。 -/
theorem int_multiplicity_chartX_discA_eq_degree_zeroPart
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) :
    (multiplicity (infinityChartX F K) (infinityDiscA F K ι b) : ℤ) =
      infinityDivisorDegree F K (infinityDifferentZeroPart F K) := by
  have hA := finrank_primaryComponent_differentInverse_quotient_eq_multiplicity_discA F K b
  have hB := int_finrank_primaryComponent_differentIdeal_eq_degree_zeroPart F K
  have hEq := finrank_primaryComponent_differentIdeal_eq_differentInverse F K
  calc
    (multiplicity (infinityChartX F K) (infinityDiscA F K ι b) : ℤ) =
        (Module.finrank F (Ideal.primaryComponent
          (infinityDifferentInverseA F K ⧸ infinityIntegralInDifferentInverse F K)
          (Ideal.span {infinityChartX F K})) : ℤ) := by exact_mod_cast hA.symm
    _ = (Module.finrank F (Ideal.primaryComponent
          (InfinityIntegerRing F K ⧸
            differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K))
          (Ideal.span {infinityChartX F K})) : ℤ) := by exact_mod_cast hEq.symm
    _ = infinityDivisorDegree F K (infinityDifferentZeroPart F K) := hB

#print axioms int_multiplicity_chartX_discA_eq_degree_zeroPart

/-- 两个局部公式的汇总：A 侧为判别式重数，B 侧为零部分除子次数。 -/
theorem local_primaryComponent_discriminant_and_different_zeroPart
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (InfinityPolynomialRing F K) (InfinityIntegerRing F K)) :
    Module.finrank F (Ideal.primaryComponent
      (infinityDifferentInverseA F K ⧸ infinityIntegralInDifferentInverse F K)
      (Ideal.span {infinityChartX F K})) =
      multiplicity (infinityChartX F K) (infinityDiscA F K ι b) ∧
    (Module.finrank F (Ideal.primaryComponent
      (InfinityIntegerRing F K ⧸
        differentIdeal (InfinityPolynomialRing F K) (InfinityIntegerRing F K))
      (Ideal.span {infinityChartX F K})) : ℤ) =
      infinityDivisorDegree F K (infinityDifferentZeroPart F K) :=
  ⟨finrank_primaryComponent_differentInverse_quotient_eq_multiplicity_discA F K b,
    int_finrank_primaryComponent_differentIdeal_eq_degree_zeroPart F K⟩

#print axioms local_primaryComponent_discriminant_and_different_zeroPart

end DifferentQuotient

end

end FormalDerivative
